//! Structural index for trusted local lean4export files. Never a kernel verdict.
use serde::de::{self, Deserialize, Deserializer, MapAccess, SeqAccess, Visitor};
use serde_json::{json, Map, Value};
use std::fmt;
use std::fs::File;
use std::io::{self, BufRead, BufReader, BufWriter, Read, Seek, SeekFrom, Write};
use std::process::ExitCode;

type Result<T> = std::result::Result<T, &'static str>;
const MAX_ROW: u64 = 16 << 20;
const MAX_BYTES: u64 = 16 << 30;
const MAX_ROWS: u64 = 200_000_000;

// A duplicate key would silently replace a reference in serde_json::Value.
// Check nested objects as well as the two outer record keys.
struct Unique(Value);
struct Json;
impl<'de> Deserialize<'de> for Unique {
    fn deserialize<D: Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
        d.deserialize_any(Json).map(Unique)
    }
}
impl<'de> Visitor<'de> for Json {
    type Value = Value;
    fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "JSON with distinct object keys")
    }
    fn visit_bool<E>(self, x: bool) -> std::result::Result<Value, E> { Ok(x.into()) }
    fn visit_u64<E>(self, x: u64) -> std::result::Result<Value, E> { Ok(x.into()) }
    fn visit_i64<E>(self, x: i64) -> std::result::Result<Value, E> { Ok(x.into()) }
    fn visit_f64<E>(self, x: f64) -> std::result::Result<Value, E> { Ok(x.into()) }
    fn visit_str<E>(self, x: &str) -> std::result::Result<Value, E> { Ok(x.into()) }
    fn visit_unit<E>(self) -> std::result::Result<Value, E> { Ok(Value::Null) }
    fn visit_seq<A: SeqAccess<'de>>(self, mut a: A) -> std::result::Result<Value, A::Error> {
        let mut items = Vec::new();
        while let Some(Unique(v)) = a.next_element()? { items.push(v); }
        Ok(Value::Array(items))
    }
    fn visit_map<A: MapAccess<'de>>(self, mut a: A) -> std::result::Result<Value, A::Error> {
        let mut items = Map::new();
        while let Some((k, Unique(v))) = a.next_entry::<String, Unique>()? {
            if items.insert(k, v).is_some() { return Err(de::Error::custom("duplicate key")); }
        }
        Ok(Value::Object(items))
    }
}

fn number(x: &Value) -> Result<u32> {
    x.as_u64().and_then(|i| u32::try_from(i).ok()).ok_or("expected u32")
}
fn prior(x: &Value, size: usize) -> Result<usize> {
    let id = number(x)? as usize;
    if id >= size { return Err("missing or forward reference"); }
    Ok(id)
}
fn array(x: &Value) -> Result<&[Value]> {
    x.as_array().map(Vec::as_slice).ok_or("expected array")
}
fn fields(x: &Value, keys: &[&str]) -> Result<()> {
    let m = x.as_object().ok_or("expected object")?;
    if m.len() != keys.len() || !keys.iter().all(|&k| m.contains_key(k)) {
        return Err("unexpected fields");
    }
    Ok(())
}

#[derive(Default)]
struct Index {
    // The anonymous name and level zero are implicit and have no file offset.
    names: Vec<u64>,
    levels: Vec<u64>,
    exprs: Vec<u64>,
    widths: Vec<u32>,
    declarations: Vec<u64>,
    lines: u64,
    bytes: u64,
    version: String,
}

impl Index {
    fn name(&self, n: &Value) -> Result<usize> { prior(n, self.names.len()+1) }
    fn level(&self, n: &Value) -> Result<usize> { prior(n, self.levels.len()+1) }
    fn width(&self, n: &Value) -> Result<u32> {
        Ok(self.widths[prior(n, self.widths.len())?])
    }
    fn names_in(&self, xs: &Value) -> Result<()> {
        for x in array(xs)? { self.name(x)?; }
        Ok(())
    }
    fn expr(&self, tag: &str, v: &Value) -> Result<u32> {
        match tag {
            "sort" => { self.level(v)?; }
            "bvar" => return number(v)?.checked_add(1).ok_or("width overflow"),
            "const" => {
                fields(v, &["name","us"])?;
                self.name(&v["name"])?;
                for u in array(&v["us"])? { self.level(u)?; }
            }
            "app" => {
                fields(v, &["fn","arg"])?;
                return Ok(self.width(&v["fn"])?.max(self.width(&v["arg"])?));
            }
            "proj" => {
                fields(v, &["typeName","idx","struct"])?;
                self.name(&v["typeName"])?;
                number(&v["idx"])?;
                return self.width(&v["struct"]);
            }
            "mdata" => {
                fields(v, &["expr","data"])?;
                if !v["data"].is_object() { return Err("metadata map"); }
                return self.width(&v["expr"]);
            }
            "lam" | "forallE" | "letE" => {
                self.name(&v["name"])?;
                let mut w = self.width(&v["type"])?;
                if tag == "letE" {
                    fields(v, &["name","type","value","body","nondep"])?;
                    if !v["nondep"].is_boolean() { return Err("let annotation"); }
                    w = w.max(self.width(&v["value"])?);
                } else {
                    fields(v, &["name","type","body","binderInfo"])?;
                    if !matches!(v["binderInfo"].as_str(),
                        Some("default" | "implicit" | "strictImplicit" | "instImplicit")) {
                        return Err("binder annotation");
                    }
                }
                return Ok(w.max(self.width(&v["body"])?.saturating_sub(1)));
            }
            "strVal" if v.is_string() => {}
            "natVal" => {
                let s = v.as_str().ok_or("natural")?;
                if s.is_empty() || (s.len()>1 && s.starts_with('0')) ||
                    !s.bytes().all(|c| c.is_ascii_digit()) { return Err("natural"); }
            }
            "byteArrayVal" if self.version == "3.2.0" => {
                let s = v.as_str().ok_or("bytes")?;
                if s.len()%2 != 0 || !s.bytes().all(|c| matches!(c,b'0'..=b'9'|b'a'..=b'f')) {
                    return Err("hex literal");
                }
            }
            _ => return Err("unknown expression or invalid literal"),
        }
        Ok(0)
    }
    fn signature(&self, v: &Value) -> Result<()> {
        self.name(&v["name"])?;
        self.names_in(&v["levelParams"])?;
        self.width(&v["type"])?;
        if let Some(all) = v.get("all") { self.names_in(all)?; }
        Ok(())
    }
    fn declaration(&self, tag: &str, v: &Value) -> Result<()> {
        match tag {
            "axiom" | "quot" => self.signature(v)?,
            "def" | "opaque" | "thm" => {
                self.signature(v)?;
                self.width(&v["value"])?;
            }
            "inductive" => {
                if array(&v["types"])?.is_empty() { return Err("empty block"); }
                for t in array(&v["types"])? {
                    self.signature(t)?;
                    self.names_in(&t["ctors"])?;
                }
                for c in array(&v["ctors"])? {
                    self.signature(c)?;
                    self.name(&c["induct"])?;
                }
                for r in array(&v["recs"])? {
                    self.signature(r)?;
                    for rule in array(&r["rules"])? {
                        self.name(&rule["ctor"])?;
                        self.width(&rule["rhs"])?;
                    }
                }
            }
            _ => return Err("unknown declaration"),
        }
        Ok(())
    }
    fn record(&mut self, v: &Value) -> Result<()> {
        if self.lines == 1 {
            fields(v, &["meta"])?;
            let fmt = &v["meta"]["format"]["version"];
            if !matches!(fmt.as_str(), Some("3.1.0" | "3.2.0")) { return Err("format"); }
            self.version = fmt.as_str().unwrap().to_owned();
            return Ok(());
        }
        let m = v.as_object().ok_or("record")?;
        if m.len() == 1 {
            let (tag, obj) = m.iter().next().unwrap();
            self.declaration(tag, obj)?;
            self.declarations.push(self.bytes);
            return Ok(());
        }
        if m.len() != 2 { return Err("record shape"); }
        let key = ["ie", "in", "il"].into_iter().find(|k| m.contains_key(*k)).ok_or("index")?;
        let idx = number(&m[key])? as usize;
        let (tag, obj) = m.iter().find(|(k, _)| *k != key).unwrap();
        match key {
            "ie" if idx == self.exprs.len() => {
                let width = self.expr(tag, obj)?;
                self.widths.push(width);
                self.exprs.push(self.bytes);
            }
            "in" if idx == self.names.len()+1 => {
                self.name(&obj["pre"])?;
                match tag.as_str() {
                    "num" => { fields(obj,&["pre","i"])?; number(&obj["i"])?; }
                    "str" => {
                        fields(obj,&["pre","str"])?;
                        let s = obj["str"].as_str().ok_or("name")?;
                        if s.is_empty() || s.contains('\0') { return Err("name component"); }
                    }
                    _ => return Err("name"),
                }
                self.names.push(self.bytes);
            }
            "il" if idx == self.levels.len()+1 => {
                match tag.as_str() {
                    "param" => { self.name(obj)?; }
                    "succ" => { self.level(obj)?; }
                    "max" | "imax" if array(obj)?.len() == 2 => {
                        self.level(&obj[0])?;
                        self.level(&obj[1])?;
                    }
                    _ => return Err("level"),
                }
                self.levels.push(self.bytes);
            }
            _ => return Err("nonsequential index"),
        }
        Ok(())
    }

    fn scan(&mut self, input: &mut impl BufRead) -> Result<()> {
        let mut buf = Vec::new();
        loop {
            buf.clear();
            let n = input.by_ref().take(MAX_ROW+1).read_until(b'\n', &mut buf)
                .map_err(|_| "read error")? as u64;
            if n == 0 { break; }
            self.lines += 1;
            if n > MAX_ROW || self.bytes+n > MAX_BYTES || self.lines > MAX_ROWS {
                return Err("input limit");
            }
            let Unique(v) = serde_json::from_slice(&buf).map_err(|_| "JSON or duplicate key")?;
            self.record(&v)?;
            self.bytes += n;
        }
        if self.declarations.is_empty() { return Err("no declaration records"); }
        Ok(())
    }
    fn summary(&self) -> Value {
        json!({
            "structural_only": true, "version": self.version, "bytes": self.bytes,
            "lines": self.lines, "expressions": self.exprs.len(), "names": self.names.len(),
            "levels": self.levels.len(), "declaration_rows": self.declarations.len(),
            "max_width": self.widths.iter().max().copied().unwrap_or(0),
            "index_bytes": 8*(self.lines-1) + 4*self.widths.len() as u64
        })
    }
    fn offset(&self, key: &str, id: usize) -> Option<u64> {
        match key {
            "expr" => self.exprs.get(id),
            "decl" => self.declarations.get(id),
            "name" => self.names.get(id.checked_sub(1)?),
            "level" => self.levels.get(id.checked_sub(1)?),
            _ => None,
        }.copied()
    }
}

fn run() -> Result<()> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    if !matches!(args.len(), 1 | 2 | 3) {
        return Err("usage: sprigpi-index FILE [--widths | expr|decl|name|level ID]");
    }
    let mut file = BufReader::new(File::open(&args[0]).map_err(|_| "open failed")?);
    let mut idx = Index::default();
    if let Err(msg) = idx.scan(&mut file) {
        eprint!("line {} at byte {}: ", idx.lines, idx.bytes);
        return Err(msg);
    }
    let mut out = BufWriter::new(io::stdout().lock());
    match args.len() {
        1 => writeln!(out, "{}", idx.summary()).map_err(|_| "write")?,
        2 if args[1] == "--widths" => {
            for width in idx.widths { out.write_all(&width.to_le_bytes()).map_err(|_| "write")?; }
        }
        3 => {
            let id = args[2].to_str().and_then(|s| s.parse().ok()).ok_or("bad id")?;
            let at = idx.offset(args[1].to_str().unwrap_or(""), id).ok_or("unknown ID")?;
            file.seek(SeekFrom::Start(at)).map_err(|_| "seek")?;
            let mut row = Vec::new();
            file.take(MAX_ROW+1).read_until(b'\n', &mut row).map_err(|_| "read")?;
            if row.is_empty() || row.len() as u64 > MAX_ROW { return Err("file changed"); }
            out.write_all(&row).map_err(|_| "write")?;
        }
        _ => return Err("unknown option"),
    }
    out.flush().map_err(|_| "write")
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => { eprintln!("{e}"); ExitCode::from(2) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    fn fixture() -> Vec<u8> {
        include_bytes!("../../arithmetic.ndjson").to_vec()
    }

    fn read(data: &[u8]) -> Result<Index> {
        let mut idx = Index::default();
        idx.scan(&mut Cursor::new(data))?;
        Ok(idx)
    }

    fn append(extra: &str) -> Result<Index> {
        let mut data = fixture();
        if !data.ends_with(b"\n") { data.push(b'\n'); }
        data.extend_from_slice(extra.as_bytes());
        read(&data)
    }

    #[test]
    fn round_trip_offsets() {
        let data = fixture();
        let idx = read(&data).unwrap();
        for (key, wire, id) in [("name","in",1),("level","il",1),("expr","ie",0),
                                ("expr","ie",84)] {
            let pos = idx.offset(key, id).unwrap() as usize;
            let line = data[pos..].split(|c| *c == b'\n').next().unwrap();
            let record: Value = serde_json::from_slice(line).unwrap();
            assert_eq!(record[wire], id);
        }
        assert_eq!(idx.declarations.len(), 8);
        assert_eq!(idx.offset("name", 0), None);
        assert_eq!(idx.offset("level", 0), None);
        assert_eq!(idx.offset("expr", 85), None);
        assert_eq!(idx.bytes, data.len() as u64);
    }

    #[test]
    fn exact_widths_for_open_lets_and_projection() {
        let idx = append(r#"{"ie":85,"bvar":65536}
{"ie":86,"bvar":2}
{"ie":87,"letE":{"name":0,"type":86,"value":86,"body":85,"nondep":false}}
{"ie":88,"proj":{"typeName":1,"idx":0,"struct":87}}
{"ie":89,"lam":{"type":85,"body":86,"name":0,"binderInfo":"default"}}"#).unwrap();
        assert_eq!(&idx.widths[85..], &[65537,3,65536,65536,65537]);
    }

    #[test]
    fn nested_duplicate_and_escaped_key() {
        assert!(append(r#"{"ie":85,"app":{"fn":2,"arg":4,"\u0066n":1}}"#).is_err());
        assert!(append(r#"{"ie":85,"ie":85,"bvar":0}"#).is_err());
    }

    #[test]
    fn no_truncation_or_forward_reference() {
        for s in [r#"{"ie":85,"bvar":4294967295}"#,r#"{"ie":85,"bvar":4294967296}"#,
                  r#"{"ie":85,"app":{"arg":85,"fn":1}}"#,r#"{"ie":85,"sort":2}"#,
                  r#"{"ie":87,"sort":0}"#,r#"{"ie":85,"bvar":true}"#,
                  r#"{"in":9,"str":{"pre":9,"str":"next"}}"#] {
            assert!(append(s).is_err(), "{s}");
        }
    }

    #[test]
    fn invalid_wire_values() {
        for s in [r#"{"ie":85,"strVal":"\uD800"}"#,r#"{"ie":85,"natVal":"01"}"#,
                  r#"{"ie":85,"byteArrayVal":"ffA1"}"#,r#"{"ie":85,"byteArrayVal":"a"}"#] {
            assert!(append(s).is_err(), "{s}");
        }
        assert!(append(r#"{"ie":85,"strVal":"\uD83D\uDE00"}"#).is_ok());
    }

    #[test]
    fn declaration_and_header_required() {
        assert!(read(b"").is_err());
        assert!(read(br#"{"meta":{"format":{"version":"3.2.0"}}}"#).is_err());
        assert!(append(r#"{"axiom":{"name":1,"levelParams":[],"type":999}}"#).is_err());
        assert!(append(r#"{"inductive":{"types":[],"ctors":[],"recs":[]}}"#).is_err());
    }

    #[test]
    fn wide_offsets_and_crlf() {
        let mut idx = Index::default();
        idx.scan(&mut Cursor::new(fixture())).unwrap();
        idx.bytes = (1_u64<<32) + 7;
        idx.record(&json!({"ie":85,"sort":0})).unwrap();
        assert_eq!(idx.offset("expr",85), Some((1_u64<<32)+7));
        let text = String::from_utf8(fixture()).unwrap().replace("\r\n","\n").replace('\n',"\r\n");
        let crlf = read(text.as_bytes()).unwrap();
        assert_eq!(crlf.bytes, text.len() as u64);
        assert_eq!(crlf.widths, idx.widths[..85]);
    }
}
