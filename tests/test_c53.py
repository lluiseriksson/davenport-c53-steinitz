import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import verify_zero_float as vzf


def test_ast_zero_float():
    assert vzf.ast_zero_float_audit(vzf.__file__) == (0, 0, 0)


def test_prelims_and_reiher():
    res = vzf.verify_chu_vandermonde_and_reiher()
    assert res["primes_checked"] == 25
    assert res["max_prime"] == 101


def test_theorem1_steinitz():
    res = vzf.verify_theorem1_steinitz()
    assert res["primes_checked"] == 94
    assert res["pairs_checked"] == 10970


def test_theorem2_universal_dk():
    res = vzf.verify_theorem2_universal_dk()
    assert res["primes_checked_univ"] == 297
    assert res["asymptotic_slope"] == Fraction(82283, 13122)
    assert res["asymptotic_slope"] < Fraction(355, 54)


def test_theorem3_quadric_and_p7():
    res = vzf.verify_theorem3_quadric_and_p7()
    assert res["s_le_8_C7_3"] == 87
    assert res["A_7"] == 32


def test_theorem4_eta5_and_negative_controls():
    res4 = vzf.verify_theorem4_eta5()
    assert res4["f_5"] == {1: 5, 2: 8, 3: 9}
    assert res4["size8_slices"] == 90
    assert res4["size7_slices"] == 420
    assert res4["eight_cliques_saturated"] == 330
    res6 = vzf.verify_negative_controls(res4["edel_32_witness_core"])
    assert res6["edel_32_verified"] is True


def test_theorem5_global_c53():
    res = vzf.verify_theorem5_global_c53()
    assert res["full_unconditional"] == Fraction(62, 19)
    assert res["no_reiher_unconditional"] == Fraction(249, 76)
    assert res["pure_algebraic"] == Fraction(57, 17)
    assert res["divisors_checked"] == 239
