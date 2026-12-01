Numerical supplement for Goldbach_1745928_V7_EN

V7 uses the original seven certificate generators and transcripts. To check
its revised endpoints, both count bounds and the bracket for the cutoff,
run the following command with Python 3 from the extracted folder.

    python supplement/verify_refined.py

The historical verify.py checks the V6 comparison. To regenerate all seven
transcripts with Python and NumPy from a POSIX shell or Git Bash, run

    cd supplement
    bash run_all.sh
    python verify_refined.py
