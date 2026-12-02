Numerical supplements for Goldbach_1745928

The archive Goldbach_1745928_V8_EN_Numerical_Supplement.zip is the current
package; it contains the same seven certificate generators and transcripts
as the V7 archive. To check the V8 endpoints, run

    python supplement/verify_refined.py

from the extracted folder. The historical verify.py checks the V6 comparison.
To regenerate all seven transcripts with Python and NumPy from a POSIX shell
or Git Bash, run

    cd supplement
    bash run_all.sh
    python verify_refined.py
