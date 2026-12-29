"""Replay Lean market outcomes in a signed LiteSVM bank with no RPC access."""

import argparse
import subprocess
import tempfile
from collections import Counter
from pathlib import Path

import test_futarchy as bank


def observations():
    source = Path(__file__).resolve().parent / "futarchy"
    with tempfile.TemporaryDirectory() as work:
        program = Path(work) / "Replay.lean"
        program.write_text(
            "\n".join((source / f).read_text(encoding="utf-8") for f in
                      ("Markets.lean", "Replay.lean.in")), encoding="utf-8"
        )
        output = subprocess.check_output(
            ["lean", "-DwarningAsError=true", "--run", str(program)], text=True
        )
        for row in output.splitlines():
            yield tuple(map(int, row.split()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("program", type=Path)
    bank.ELF = parser.parse_args().program
    case = bank.Futarchy()
    case.setUp()
    counts = Counter()
    for fee, up, down, outcome, base, quote in observations():
        # Only the bank fixture injects observations. This is the boundary
        # between the off-chain mathematical model and the on-chain handler.
        decision = bank.market(up, down)
        case.seed(bank.MARKET, decision)
        case.seed(bank.PROPOSAL, bank.proposal())
        case.assertIsInstance(case.send(bank.finalize()), bank.TransactionMetadata)
        case.check_account(bank.MARKET, bank.status(decision, outcome))
        case.check_account(bank.PROPOSAL, bank.proposal(passed=int(outcome == 1), failed=int(outcome == 2)))
        if fee > 0:
            case.assertGreater(min(base, quote), 0)
        counts[outcome] += 1
    case.assertEqual(sum(counts.values()), 72)
    case.assertEqual(set(counts), {1, 2})
    print(f"72 market histories matched, {counts[1]} PASS and {counts[2]} FAIL")


if __name__ == "__main__":
    main()
