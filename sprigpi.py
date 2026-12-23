"""SprigPi, Arena release 0.2.1. Usage: python3 sprigpi.py [--explain] FILE.ndjson"""
import sys

from kernel import Budget, check
from stream import Decline, Reader, Reject


def decide(stream, limit=None):
    reader = Reader()
    budget = Budget(limit)
    try:
        check(reader, stream, budget)
    except Reject as exc:
        if budget.pending_application:
            return 2, f"decline at line {reader.line}: suspended closed application"
        if budget.pending_k:
            return 2, f"decline at line {reader.line}: unresolved reflexive index conversion"
        return 1, f"reject at line {reader.line}: {exc}"
    except Decline as exc:
        return 2, f"decline at line {reader.line}: {exc}"
    except (ValueError, RecursionError, MemoryError) as exc:
        return 2, f"decline at line {reader.line}: {type(exc).__name__}"
    return (0, f"accept: {budget.declarations} declarations, {budget.regions} regions, "
            f"{budget.steps} steps, peak {budget.peak_nodes} normal nodes per region")


def main(argv):
    explain = argv[:1] == ["--explain"]
    args = argv[1:] if explain else argv
    if len(args) != 1:
        print(__doc__, file=sys.stderr)
        return 2
    try:
        with open(args[0], "rb") as stream:
            result, message = decide(stream)
    except OSError as exc:
        result, message = 2, str(exc)
    if explain:
        print(message, file=sys.stderr)
    return result


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
