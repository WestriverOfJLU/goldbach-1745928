"""Generate the directed table and check the published count bounds."""

from fractions import Fraction as F
from math import ceil, floor
from pathlib import Path

DIRECTORY = Path(__file__).resolve().parent
TABLE_SCALE = 10**6
L_CLAIM = F("5.20024")
J_CLAIM = F("0.473564")
K_CLAIM = F("6.783")
CHEN_COUNT_CLAIM = F("1.98805")
MARGIN_CLAIM = F(3, 5000)
B = F(37301, 50000)


def rows(filename):
    return [line.split() for line in (DIRECTORY / filename).read_text().splitlines()]


def directed_units(value, direction):
    scaled = value * TABLE_SCALE
    return floor(scaled) if direction == "lower" else ceil(scaled)


def require(condition, message):
    if not condition:
        raise SystemExit(f"FAIL: {message}")


def verify():
    roots = {row[0]: F(row[-1]) for row in rows("root4000.txt")}
    components = {row[0]: F(row[1]) for row in rows("components32000.txt")}
    pair_gains = {row[0]: F(row[3]) for row in rows("pair_gain2400.txt")}
    single_gain = F(rows("single_gain5000.txt")[-1][3])

    table = [
        ("S1", "lower", roots["S1"]),
        ("S2", "lower", roots["S2"]),
        ("S3", "upper", components["S3"]),
        ("S4", "upper", components["S4"]),
        ("S5", "upper", components["S5"]),
        ("S6", "upper", components["S6"]),
        ("S7", "upper", components["S7"]),
        ("S8", "lower", components["S8"]),
        ("S9", "lower", components["S9"]),
        ("S10", "lower", components["S10"]),
        ("SBB", "lower", components["SBB"]),
        ("S3 saving", "lower", single_gain),
        ("S8 gain", "lower", pair_gains["S8"]),
        ("S9 gain", "lower", pair_gains["S9"]),
    ]

    print("Table 1 (directed rounding)")
    rounded = {}
    for name, direction, value in table:
        units = directed_units(value, direction)
        rounded[name] = F(units, TABLE_SCALE)
        whole, decimals = divmod(units, TABLE_SCALE)
        print(f"{name:10} {direction:5} {whole}.{decimals:06d}")

    # The saving decreases the upper bound for S3. The pair gains increase
    # the lower bounds for S8 and S9.
    s3 = rounded["S3"] - rounded["S3 saving"]
    s8 = rounded["S8"] + rounded["S8 gain"]
    s9 = rounded["S9"] + rounded["S9 gain"]
    lower_l = (
        6 * rounded["S1"] + rounded["S2"] - 4 * s3
        - 2 * (rounded["S4"] + rounded["S5"] + rounded["S6"])
        - rounded["S7"] + 2 * s8 + 2 * s9 + rounded["S10"] + rounded["SBB"]
    ) / 7

    upper_j = F(rows("J32000.txt")[-1][1])
    upper_u = F(rows("base4800.txt")[-1][-2])
    lower_g4 = F(rows("four1000.txt")[-1][-2])
    upper_k = upper_u - lower_g4
    require(lower_l > L_CLAIM, "rounded table does not imply L > 5.20024")
    require(upper_j < J_CLAIM, "correction certificate does not imply J < 0.473564")
    require(upper_k < K_CLAIM, "four-mark certificate does not imply U_* - G4 < 6.783")

    chen_lower = L_CLAIM - K_CLAIM * J_CLAIM
    require(chen_lower > CHEN_COUNT_CLAIM, "Chen count bound does not exceed 1.98805")

    z = (1 - B) / (1 + B)
    log_upper = 2 * sum(z**(2*i + 1) / (2*i + 1) for i in range(24))
    log_upper += 2 * z**49 / (49 * (1 - z*z))
    margin = chen_lower - K_CLAIM * log_upper
    require(margin > MARGIN_CLAIM, "final rational margin does not exceed 3/5000")

    print()
    print("L from rounded table =", lower_l)
    print("J upper =", upper_j)
    print("U_* - G4 upper =", upper_k)
    print("Chen count coefficient lower bound =", chen_lower)
    print("PASS: Chen count coefficient > 1.98805")
    print("Restricted count coefficient lower bound (approximate display) =", float(margin))
    print("PASS: margin > 3/5000")


if __name__ == "__main__":
    verify()
