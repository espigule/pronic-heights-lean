#!/usr/bin/env python3
"""Search the Lean sources of formal/ for constructs that could bypass or weaken the kernel.

Comments are removed first. The script prints the number of occurrences and of files for every
construct, writes the same table to ../reports/source_scan.txt, and fails if a forbidden
construct occurs. Usage: python3 scripts/scan_sources.py
"""
import re
import sys
from pathlib import Path

FORMAL = Path(__file__).resolve().parents[1]
FORBIDDEN = {
    'sorry': r'\bsorry\b',
    'admit': r'\badmit\b',
    'axiom declaration': r'^\s*(?:private\s+)?axiom\s',
    'native_decide': r'\bnative_decide\b',
    'ofReduceBool': r'ofReduceBool',
    'implemented_by': r'\bimplemented_by\b',
    'extern': r'@\[\s*extern',
    'unsafe': r'\bunsafe\b',
    'partial def': r'\bpartial\s+def\b',
    'opaque': r'^\s*(?:private\s+)?opaque\s',
    'run_cmd': r'\brun_cmd\b',
    '#eval': r'#eval\b',
    'debug.skipKernelTC': r'skipKernelTC',
}
NOTABLE = {
    'decide +kernel': r'\bdecide\s*\+kernel\b',
    'decide, in any form': r'\bdecide\b',
    'maxHeartbeats 0': r'\bmaxHeartbeats\s+0\b',
    # check_row in Pronic/ExplicitAnchors.lean and field_ring in Gaps/Tails.lean, abbreviations for lists of
    # standard tactics
    'own elab, macro or syntax': r'^\s*(?:elab|macro|syntax|macro_rules|elab_rules)\b',
}


def without_comments(text):
    """Remove nested block comments and line comments."""
    out, depth, i = [], 0, 0
    while i < len(text):
        two = text[i:i + 2]
        if two == '/-':
            depth += 1; i += 2
        elif two == '-/' and depth:
            depth -= 1; i += 2
        elif depth:
            if text[i] == '\n':
                out.append('\n')
            i += 1
        elif two == '--':
            while i < len(text) and text[i] != '\n':
                i += 1
        else:
            out.append(text[i]); i += 1
    return ''.join(out)


def main():
    files = sorted(p for d in ('ArithmeticTopology', 'Pronic', 'Gaps', 'Review') for p in (FORMAL / d).rglob('*.lean'))
    files += [FORMAL / 'AllRoots.lean', FORMAL / 'Pronic.lean', FORMAL / 'Gaps.lean']
    texts = [without_comments(p.read_text(encoding='utf-8')) for p in files]

    def table(patterns):
        rows = []
        for name, pattern in patterns.items():
            counts = [len(re.findall(pattern, t, flags=re.M)) for t in texts]
            rows.append((name, sum(counts), sum(1 for c in counts if c)))
        return rows

    bad, notable = table(FORBIDDEN), table(NOTABLE)
    lines = [f'Lean files of formal/ scanned: {len(files)}', '', 'Forbidden (occurrences, files):']
    lines += [f'  {n:28s}{a:8d}{b:7d}' for n, a, b in bad]
    lines += ['', 'Worth knowing (occurrences, files):']
    lines += [f'  {n:28s}{a:8d}{b:7d}' for n, a, b in notable]
    passed = not any(a for _, a, _ in bad)
    lines += ['', 'SCAN PASSED' if passed else 'SCAN FAILED']
    (FORMAL.parent / 'reports' / 'source_scan.txt').write_text('\n'.join(lines) + '\n', encoding='utf-8')
    print('\n'.join(lines))
    return 0 if passed else 1


if __name__ == '__main__':
    sys.exit(main())
