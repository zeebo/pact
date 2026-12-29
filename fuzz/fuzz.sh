#!/bin/bash
# Usage: ./fuzz.sh SEED COUNT
# Any "UNSOUND" line is a bug in the checker.
set -e
cd "$(dirname "$0")"
go build -C .. ${PACT_MODFILE:+-modfile=$PACT_MODFILE} -o fuzz/pactvet ./cmd/pactvet
python3 gen.py "$1" "$2"
(go vet -vettool="$PWD/pactvet" ./gen || true) > out.txt 2>&1
python3 - > rejected.txt <<'P'
import re, sys
own, cur, out = [], None, set()
for l in open('gen/gen.go'):
    if m := re.match(r'func ([FGHNC]\d+)\(', l): cur = m[1]
    own.append(cur)
for l in open('out.txt'):
    if m := re.search(r'gen\.go:(\d+):\d+: ', l): out.add(own[int(m[1]) - 1])
    elif not l.startswith('#'): sys.exit('unexpected vet output: ' + l)
print(*out)
P
# Run "go eat(x)" inline, so that results are deterministic, and stub out the
# locks, since a rejected program may well deadlock. The oracle tracks them.
sed -i.bak -E 's/go eat\(/eat(/; s/(g|cs)\.mu\.R?(Un)?[lL]ock\(\)/nop()/' gen/gen.go && rm gen/gen.go.bak
go run ./run rejected.txt
