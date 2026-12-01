#!/bin/sh
set -eu
cd "$(dirname "$0")"
python root.py 4000 > root4000.txt
python components.py 32000 > components32000.txt
python correction.py 32000 upper > J32000.txt
python pair_gain.py 2400 > pair_gain2400.txt
python single_gain.py 5000 > single_gain5000.txt
python base.py 4800 > base4800.txt
python four_endpoint.py 1000 > four1000.txt
python verify.py > verified_scalar.txt
cat verified_scalar.txt
