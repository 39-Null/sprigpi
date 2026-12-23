"""Stream per-declaration work for diagnosis. Never produces a proof verdict."""
import argparse
import json
import sys

from kernel import Budget, _check_declarations
from stream import Block, Decline, Reader, Reject


class TracedReader(Reader):
    def __init__(self, budget, emit):
        super().__init__()
        self.budget = budget
        self.emit = emit
        self.active = None

    def declarations(self, rows):
        for decl in super().declarations(rows):
            if isinstance(decl, Block):
                tag, name = "inductive", None
            else:
                tag, name = decl.tag, decl.name
            b = self.budget
            self.active = dict(line=self.line, tag=tag, name=name, start=b.steps,
                               installed_before=b.declarations, exprs=len(self.exprs))
            yield decl
            self.finish("returned")

    def finish(self, state):
        if self.active is not None:
            event, self.active = self.active, None
            b = self.budget
            self.emit(dict(event, state=state, ticks=b.steps - event["start"],
                           installed=b.declarations - event["installed_before"]))


def trace(stream, emit, limit=None):
    """Follow only the semantic prefix, including work on the stopping row.

    Returned rows may include quarantined declarations. A later malformed
    wire row can take precedence in the real checker. No tail scan here.
    """
    budget = Budget(limit)
    reader = TracedReader(budget, emit)
    rows = (obj for _, obj, _ in reader.validated(stream))
    stop = None
    try:
        _check_declarations(reader, rows, budget)
    except (Decline, Reject, ValueError, RecursionError, MemoryError) as exc:
        reader.finish("interrupted")
        stop = dict(kind=type(exc).__name__, reason=str(exc))
    return dict(diagnostic=True, line=reader.line, steps=budget.steps,
                installed=budget.declarations, stop=stop)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file")
    parser.add_argument("--limit", type=int, help="fixed work limit instead of adaptive")
    args = parser.parse_args()
    if args.limit is not None and args.limit < 1:
        parser.error("limit must be positive")
    with open(args.file, "rb") as stream:
        summary = trace(stream, lambda row: print(json.dumps(row)), args.limit)
    print(json.dumps(summary), file=sys.stderr)


if __name__ == "__main__":
    main()
