"""Check the V7 bounds from the original rational transcripts."""

from fractions import Fraction as F

from verify import require, rows


def log_bounds(b):
    """Enclose log(1/b) by the positive atanh series and its tail."""
    z = (1 - b) / (1 + b)
    n = 8
    partial = 2 * sum(z ** (2 * j + 1) / (2 * j + 1) for j in range(n))
    return partial, partial + 2 * z ** (2 * n + 1) / ((2 * n + 1) * (1 - z * z))


def verify_refinement():
    roots = {row[0]: F(row[-1]) for row in rows("root4000.txt")}
    components = {row[0]: F(row[1]) for row in rows("components32000.txt")}
    pair_gains = {row[0]: F(row[3]) for row in rows("pair_gain2400.txt")}
    s3_saving = F(rows("single_gain5000.txt")[-1][3])
    signed = (
        6 * roots["S1"] + roots["S2"] - 4 * (components["S3"] - s3_saving)
        - 2 * sum(components[name] for name in ("S4", "S5", "S6"))
        - components["S7"] + 2 * (components["S8"] + pair_gains["S8"])
        + 2 * (components["S9"] + pair_gains["S9"])
        + components["S10"] + components["SBB"]
    ) / 7
    j_endpoint = F(rows("J32000.txt")[-1][1])
    k_endpoint = F(rows("base4800.txt")[-1][-2]) - F(rows("four1000.txt")[-1][-2])

    lower_l, upper_j, upper_k = F("5.20025515"), F("0.473563690"), F("6.78273257")
    require(lower_l < signed, "L endpoint")
    require(j_endpoint < upper_j, "J endpoint")
    require(k_endpoint < upper_k, "K endpoint")
    ordinary = lower_l - upper_k * upper_j
    require(ordinary > F("1.98819"), "ordinary coefficient")
    print(f"PASS: ordinary coefficient > 1.98819 ({float(ordinary):.16g})")
    for b, count in [(F("0.745928"), F(1, 400000)), (F("0.745994"), F(3, 5000))]:
        restricted = ordinary - upper_k * log_bounds(b)[1]
        require(count < restricted, f"restricted coefficient at b={b}")
        print(f"PASS: at b={float(b)}, restricted coefficient > {count} ({float(restricted):.16g})")

    cutoff_lo, cutoff_hi = F("0.745927704"), F("0.745927705")
    require(signed < k_endpoint * (j_endpoint + log_bounds(cutoff_lo)[0]), "cutoff lower endpoint")
    require(k_endpoint * (j_endpoint + log_bounds(cutoff_hi)[1]) < signed, "cutoff upper endpoint")
    print("PASS: original certificate cutoff lies in (0.745927704, 0.745927705)")


if __name__ == "__main__":
    verify_refinement()
