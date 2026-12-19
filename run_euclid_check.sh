#!/bin/bash
# In a throwaway container of rocq/rocq-prover:9.1. The folder /src holds:
#   Why3/Base.v, Why3/why3/Ref/Ref.v            (from generation/rocq of NTP4VC, no change)
#   gcd_EuclideanAlgorithmIterative_euclidqtvc.v (from data/why3/pearl/gcd_vcg/rocq, no change)
#   euclid_is_false.v                            (the check)
rocq --version | head -1
for pkg in coq-stdpp coq-stdpp-bitvector; do
  for try in 1 2 3; do
    if opam install -y "$pkg" > "/tmp/opam-$pkg-$try.log" 2>&1; then echo "installed $pkg (try $try)"; break; fi
    echo "try $try of $pkg failed"; tail -5 "/tmp/opam-$pkg-$try.log"; sleep 5
  done
done
opam list 2>/dev/null | grep -i stdpp
mkdir -p /tmp/w && cd /tmp/w && cp -r /src/* . && find . -name '*.v' -exec sed -i 's/\r$//' {} +
set -e
echo "== Why3/Base.v";         rocq compile -Q Why3 Why3 Why3/Base.v
echo "== Why3/why3/Ref/Ref.v"; rocq compile -Q Why3 Why3 Why3/why3/Ref/Ref.v
echo "== the condition of NTP4VC, as it is"
rocq compile -Q Why3 Why3 -Q . Bench gcd_EuclideanAlgorithmIterative_euclidqtvc.v
echo "== the check"
rocq compile -Q Why3 Why3 -Q . Bench euclid_is_false.v
echo "ALL-DONE"
