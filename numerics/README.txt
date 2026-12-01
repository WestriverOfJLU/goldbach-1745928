Numerical supplement for Goldbach_174602_V6_EN

The supplement directory contains seven certificate generators, their
transcripts, and the final verifier. To check the stored rational
endpoints and both representation-count bounds, run

    cd supplement
    python verify.py

To regenerate the transcripts from a POSIX shell or Git Bash, run

    bash run_all.sh

The recomputation uses Python and NumPy. This package was checked with
Python 3.13.1 and NumPy 2.4.3.
