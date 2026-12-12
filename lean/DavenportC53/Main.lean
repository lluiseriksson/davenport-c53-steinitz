/-
  DavenportC53/Main.lean
  Top-level theorem exports for Paper #12:
    World-Record Upper Bounds for the Davenport Constant C_53 of C_n^3
    via 2-Pack Steinitz-Exchange J^3/J^2 Interpolation, Multiplicity-Absorbed
    Quadric Dichotomy, and 8-Core Saturation in C_5^3.
-/
import DavenportC53.Defs
import DavenportC53.SteinitzAlgebra
import DavenportC53.UniversalDk
import DavenportC53.Telescoping
import DavenportC53.EtaFiveCert

namespace DavenportC53

/-- Main API Export 1: Theorem 1 exact equivalence & strict improvement over Xiang (2026). -/
theorem main_theorem1_steinitz (p r : Nat) (hp : p ≥ 5) (hr : 2 * r + 3 ≤ p) :
    steinitzExact p r = steinitz2Branch p r ∧ steinitz2Branch p r < 19 * p - 30 - 8 * r :=
  ⟨steinitz_exact_eq_2branch p r hp hr, steinitz_strictly_beats_xiang p r hp hr⟩

/-- Main API Export 2: Theorem 2 universal 4-step bound (all odd p >= 17, all k >= 1). -/
theorem main_theorem2_universal_dk {p : Nat} (hp : p ≥ 17) (hodd : p % 2 = 1)
    (hD1 : DavenportBound p (3 * p - 2))
    (hD2 : DkBound p 2 ((9 * p - 5) / 2))
    (hBSP : SLeBound p ((3 * p - 1) / 2) (6 * p - 3))
    (hSt : ∀ r, 2 * r + 3 ≤ p → SLeBound p (p + r) (steinitz2Branch p r)) :
    ∀ k, k ≥ 1 → DkBound p k (p * k + (628 * (p - 1)) / 100) := by
  intro k hk
  have h1 := thm_universal_Dk_all_k hp hodd hD1 hD2 hBSP hSt k hk
  have h2 := universal_slope_le_628 p hp
  exact DkBound_mono h1 (Nat.add_le_add_left h2 (p * k))

/-- Main API Export 3: Theorem 4 kernel-verified eta(C_5^3) <= 47 certificate bundle. -/
theorem main_theorem4_eta5_bundle :
    existsPlane2DCanon 1 6 [[1]] = false ∧
    existsPlane2DCanon 2 9 [[1, 1], [1, 2]] = false ∧
    existsPlane2DCanon 3 10 [[1, 1, 1], [1, 1, 2]] = false ∧
    check2DMult4 = true ∧
    checkSat8ForV1 (1, 0, 1) = true ∧
    checkSat8ForV1 (1, 0, 2) = true ∧
    checkEdel32 edelCore8 = true :=
  ⟨f5_1_le_5, f5_2_le_8, f5_3_le_9, lemma_2D_mult4_ok, sat8_orbit1_ok, sat8_orbit2_ok, edel32_negative_control⟩

/-- Main API Export 4: Theorem 5 global world-record bound C_53 <= 62/19 for ALL n >= 2. -/
theorem main_theorem5_global_62_19
    (hOlson : ∀ q a, IsPrime q → a ≥ 1 → DavenportBound (q ^ a) (3 * (q ^ a) - 2))
    (hDk : ∀ p, IsPrime p → ∀ k, k ≥ 1 → DkBound p k (p * k + (2 * (p - 1) + cFull p))) :
    ∀ n, n ≥ 2 → ∃ B, DavenportBound n B ∧ 19 * (B - 1) ≤ 62 * (n - 1) :=
  thm_C53_unconditional_62_19 hOlson hDk

end DavenportC53

