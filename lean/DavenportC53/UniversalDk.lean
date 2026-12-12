/-
  DavenportC53/UniversalDk.lean
  Standalone pure-Init Lean 4.36.0 proofs of Theorem 2 and exact local D_k(C_p^3) bounds:
    - All-k >= 1 stabilization (no k >= k0 side condition!)
    - Exact 4-step universal closed-form D_k(C_p^3) <= p*k + (82283*p - 133257)/13122
      and <= p*k + 628*(p - 1)/100 for ALL odd primes p >= 17 and ALL k >= 1
    - Exact local D_k(C_p^3) <= p*k + A(p) for p in {2, 3, 5, 7, 11, 13} across all three
      regimes (full unconditional, no-Reiher unconditional, purely algebraic)
-/
import DavenportC53.Defs
import DavenportC53.SteinitzAlgebra

namespace DavenportC53

/-- Monotonicity in k: k1 <= k2 and DkBound p k2 B implies DkBound p k1 B. -/
theorem DkBound_le_k {n k1 k2 B : Nat} (hle : k1 ≤ k2) (h : DkBound n k2 B) :
    DkBound n k1 B := by
  intro S hS
  rcases h S hS with ⟨cols, hlen, hok⟩
  exact ⟨cols, hlen, fun c hc1 hc2 => hok c hc1 (Nat.le_trans hc2 hle)⟩

/-- Six BSP steps from D_2(C_p^3) <= (9p - 5)/2 give D_k(C_p^3) <= (9p-5)/2 + (k-2)*(3p-1)/2
    for 2 <= k <= 8, and in particular D_8(C_p^3) <= (27p - 11)/2. -/
theorem bsp_ladder {p : Nat} (hp : p ≥ 5) (hodd : p % 2 = 1)
    (hD2 : DkBound p 2 ((9 * p - 5) / 2))
    (hBSP : SLeBound p ((3 * p - 1) / 2) (6 * p - 3)) :
    DkBound p 2 ((9 * p - 5) / 2) ∧
    DkBound p 3 ((12 * p - 6) / 2) ∧
    DkBound p 4 ((15 * p - 7) / 2) ∧
    DkBound p 5 ((18 * p - 8) / 2) ∧
    DkBound p 6 ((21 * p - 9) / 2) ∧
    DkBound p 7 ((24 * p - 10) / 2) ∧
    DkBound p 8 ((27 * p - 11) / 2) := by
  have hp0 : p > 0 := by omega
  have hD3 : DkBound p 3 ((12 * p - 6) / 2) :=
    DkBound_mono (freeze_schmid_step hp0 hD2 hBSP) (by omega)
  have hD4 : DkBound p 4 ((15 * p - 7) / 2) :=
    DkBound_mono (freeze_schmid_step hp0 hD3 hBSP) (by omega)
  have hD5 : DkBound p 5 ((18 * p - 8) / 2) :=
    DkBound_mono (freeze_schmid_step hp0 hD4 hBSP) (by omega)
  have hD6 : DkBound p 6 ((21 * p - 9) / 2) :=
    DkBound_mono (freeze_schmid_step hp0 hD5 hBSP) (by omega)
  have hD7 : DkBound p 7 ((24 * p - 10) / 2) :=
    DkBound_mono (freeze_schmid_step hp0 hD6 hBSP) (by omega)
  have hD8 : DkBound p 8 ((27 * p - 11) / 2) :=
    DkBound_mono (freeze_schmid_step hp0 hD7 hBSP) (by omega)
  exact ⟨hD2, hD3, hD4, hD5, hD6, hD7, hD8⟩

/-- Theorem 2 (Universal 4-Step Freeze-Schmid Bound for all odd p >= 17, all k >= 1):
    Given D_1 <= 3p-2, D_2 <= (9p-5)/2, BSP s_{<=(3p-1)/2} <= 6p-3, and Theorem 1
    (2-Pack Steinitz-Exchange s_{<=p+r} <= max(18p-29-8r, 19p-36-17r)),
    we prove constructively for EVERY odd p >= 17 and EVERY k >= 1:
      D_k(C_p^3) <= p * k + (82283 * p - 133257) / 13122
    and consequently:
      D_k(C_p^3) <= p * k + 628 * (p - 1) / 100. -/
theorem thm_universal_Dk_all_k {p : Nat} (hp : p ≥ 17) (hodd : p % 2 = 1)
    (hD1 : DavenportBound p (3 * p - 2))
    (hD2 : DkBound p 2 ((9 * p - 5) / 2))
    (hBSP : SLeBound p ((3 * p - 1) / 2) (6 * p - 3))
    (hSt : ∀ r, 2 * r + 3 ≤ p → SLeBound p (p + r) (steinitz2Branch p r)) :
    ∀ k, k ≥ 1 → DkBound p k (p * k + (82283 * p - 133257) / 13122) := by
  have hp0 : p > 0 := by omega
  have ⟨_, hD3, hD4, hD5, hD6, hD7, hD8⟩ := bsp_ladder (by omega) hodd hD2 hBSP
  -- Step 1: r1 = (7*p - 34) / 18 -> D9 <= (134*p - 66) / 9
  let r1 := (7 * p - 34) / 18
  have hr1 : 2 * r1 + 3 ≤ p := by omega
  have hD9 : DkBound p 9 ((134 * p - 66) / 9) := by
    have hstep := freeze_schmid_step hp0 hD8 (hSt r1 hr1)
    refine DkBound_mono hstep ?_
    unfold steinitz2Branch; dsimp only [r1]; omega
  -- Step 2: r2 = (19*p - 133) / 81 -> D10 <= (1306*p - 726) / 81
  let r2 := (19 * p - 133) / 81
  have hr2 : 2 * r2 + 3 ≤ p := by omega
  have hD10 : DkBound p 10 ((1306 * p - 726) / 81) := by
    have hstep := freeze_schmid_step hp0 hD9 (hSt r2 hr2)
    refine DkBound_mono hstep ?_
    unfold steinitz2Branch; dsimp only [r2]; omega
  -- Step 3: r3 = (76*p - 448) / 729 -> D11 <= (12559*p - 6981) / 729
  let r3 := (76 * p - 448) / 729
  have hr3 : 2 * r3 + 3 ≤ p := by omega
  have hD11 : DkBound p 11 ((12559 * p - 6981) / 729) := by
    have hstep := freeze_schmid_step hp0 hD10 (hSt r3 hr3)
    refine DkBound_mono hstep ?_
    unfold steinitz2Branch; dsimp only [r3]; omega
  -- Step 4: r4 = (563*p - 7600) / 13122 -> D12 <= 12*p + (82283*p - 133257) / 13122
  have hstep4_le : ∀ (q11 rem11 r4 rem4 A remA : Nat),
      729 * q11 + rem11 = 12559 * p - 6981 → rem11 < 729 →
      13122 * r4 + rem4 = 563 * p - 7600 → rem4 < 13122 →
      13122 * A + remA = 82283 * p - 133257 → remA < 13122 →
      2 * r4 + 3 ≤ p ∧
      max (q11 + (p + r4)) (steinitz2Branch p r4 - 1) ≤ p * 12 + A ∧
      p * (12 + 1) + A ≥ steinitz2Branch p 0 - 1 ∧
      3 * p - 2 ≤ p * 1 + A ∧
      (9 * p - 5) / 2 ≤ p * 2 + A ∧
      (12 * p - 6) / 2 ≤ p * 3 + A ∧
      (15 * p - 7) / 2 ≤ p * 4 + A ∧
      (18 * p - 8) / 2 ≤ p * 5 + A ∧
      (21 * p - 9) / 2 ≤ p * 6 + A ∧
      (24 * p - 10) / 2 ≤ p * 7 + A ∧
      (27 * p - 11) / 2 ≤ p * 8 + A ∧
      (134 * p - 66) / 9 ≤ p * 9 + A ∧
      (1306 * p - 726) / 81 ≤ p * 10 + A ∧
      q11 ≤ p * 11 + A := by
    intro q11 rem11 r4 rem4 A remA h11 m11 h4 m4 hA mA
    unfold steinitz2Branch
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
            by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hall := hstep4_le ((12559 * p - 6981) / 729) ((12559 * p - 6981) % 729)
    ((563 * p - 7600) / 13122) ((563 * p - 7600) % 13122)
    ((82283 * p - 133257) / 13122) ((82283 * p - 133257) % 13122)
    (Nat.div_add_mod _ 729) (Nat.mod_lt _ (by decide))
    (Nat.div_add_mod _ 13122) (Nat.mod_lt _ (by decide))
    (Nat.div_add_mod _ 13122) (Nat.mod_lt _ (by decide))
  rcases hall with ⟨hr4, h12le, hstab, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8, hk9, hk10, hk11⟩
  have hD12 : DkBound p 12 (p * 12 + (82283 * p - 133257) / 13122) :=
    DkBound_mono (freeze_schmid_step hp0 hD11 (hSt _ hr4)) h12le
  have heta : SLeBound p p (steinitz2Branch p 0) := by simpa using hSt 0 (by omega)
  have hge12 := linear_stabilization hp0 hD12 heta hstab
  intro k hk
  rcases Decidable.em (k ≥ 12) with hk12 | hk12
  · exact hge12 k hk12
  · have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
                  k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact DkBound_mono (davenport_iff_D1 hD1) hk1
    · exact DkBound_mono hD2 hk2
    · exact DkBound_mono hD3 hk3
    · exact DkBound_mono hD4 hk4
    · exact DkBound_mono hD5 hk5
    · exact DkBound_mono hD6 hk6
    · exact DkBound_mono hD7 hk7
    · exact DkBound_mono hD8 hk8
    · exact DkBound_mono hD9 hk9
    · exact DkBound_mono hD10 hk10
    · exact DkBound_mono hD11 hk11

/-- Clean rational corollary: (82283*p - 133257)/13122 <= 628*(p - 1)/100 for all p >= 17. -/
theorem universal_slope_le_628 (p : Nat) (hp : p ≥ 17) :
    (82283 * p - 133257) / 13122 ≤ (628 * (p - 1)) / 100 := by
  have hlin : ∀ q1 r1 q2 r2,
      13122 * q1 + r1 = 82283 * p - 133257 → r1 < 13122 →
      100 * q2 + r2 = 628 * (p - 1) → r2 < 100 → q1 ≤ q2 := by
    intro q1 r1 q2 r2 h1 m1 h2 m2; omega
  exact hlin _ _ _ _ (Nat.div_add_mod _ 13122) (Nat.mod_lt _ (by decide))
    (Nat.div_add_mod _ 100) (Nat.mod_lt _ (by decide))

/-- Local bound for p = 2: D_k(C_2^3) <= 2*k + 3 for all k >= 1. -/
theorem local_Dk_p2 (hD1 : DavenportBound 2 4)
    (hS3 : SLeBound 2 3 5) (hEta : SLeBound 2 2 8) :
    ∀ k, k ≥ 1 → DkBound 2 k (2 * k + 3) := by
  have hD2 : DkBound 2 2 (2 * 2 + 3) :=
    DkBound_mono (freeze_schmid_step (by omega) (davenport_iff_D1 hD1) hS3) (by omega)
  have hge2 := linear_stabilization (by omega) hD2 hEta (by omega)
  intro k hk
  rcases Decidable.em (k ≥ 2) with h2 | h2
  · exact hge2 k h2
  · have : k = 1 := by omega
    subst this
    exact DkBound_mono (davenport_iff_D1 hD1) (by omega)

/-- Local bound for p = 3: D_k(C_3^3) <= 3*k + 6 for all k >= 1. -/
theorem local_Dk_p3 (hD1 : DavenportBound 3 7)
    (hS4 : SLeBound 3 4 10) (hEta : SLeBound 3 3 17) :
    ∀ k, k ≥ 1 → DkBound 3 k (3 * k + 6) := by
  have hD2 : DkBound 3 2 11 :=
    DkBound_mono (freeze_schmid_step (by omega) (davenport_iff_D1 hD1) hS4) (by omega)
  have hD3 : DkBound 3 3 (3 * 3 + 6) :=
    DkBound_mono (freeze_schmid_step (by omega) hD2 hS4) (by omega)
  have hge3 := linear_stabilization (by omega) hD3 hEta (by omega)
  intro k hk
  rcases Decidable.em (k ≥ 3) with h3 | h3
  · exact hge3 k h3
  · have : k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl
    · exact DkBound_mono (davenport_iff_D1 hD1) (by omega)
    · exact DkBound_mono hD2 (by omega)

/-- Local bound for p = 5 with Theorem 4 (eta(C_5^3) <= 47): D_k(C_5^3) <= 5*k + 16 for all k >= 1. -/
theorem local_Dk_p5_eta47 (hD1 : DavenportBound 5 13)
    (hD2 : DkBound 5 2 20) (hBSP : SLeBound 5 7 27) (hEta : SLeBound 5 5 47) :
    ∀ k, k ≥ 1 → DkBound 5 k (5 * k + 16) := by
  have hD3 : DkBound 5 3 27 := DkBound_mono (freeze_schmid_step (by omega) hD2 hBSP) (by omega)
  have hD4 : DkBound 5 4 34 := DkBound_mono (freeze_schmid_step (by omega) hD3 hBSP) (by omega)
  have hD5 : DkBound 5 5 (5 * 5 + 16) := DkBound_mono (freeze_schmid_step (by omega) hD4 hBSP) (by omega)
  have hge5 := linear_stabilization (by omega) hD5 hEta (by omega)
  intro k hk
  rcases Decidable.em (k ≥ 5) with h5 | h5
  · exact hge5 k h5
  · have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact DkBound_mono (davenport_iff_D1 hD1) (by omega)
    · exact DkBound_mono hD2 (by omega)
    · exact DkBound_mono hD3 (by omega)
    · exact DkBound_mono hD4 (by omega)

/-- Purely algebraic local bound for p = 5 (Theorem 1 only): D_k(C_5^3) <= 5*k + 20 for all k >= 1. -/
theorem local_Dk_p5_pure (hD1 : DavenportBound 5 13)
    (hD2 : DkBound 5 2 20) (hBSP : SLeBound 5 7 27)
    (hS6 : SLeBound 5 6 53) (hEta : SLeBound 5 5 61) :
    ∀ k, k ≥ 1 → DkBound 5 k (5 * k + 20) := by
  have hD3 : DkBound 5 3 27 := DkBound_mono (freeze_schmid_step (by omega) hD2 hBSP) (by omega)
  have hD4 : DkBound 5 4 34 := DkBound_mono (freeze_schmid_step (by omega) hD3 hBSP) (by omega)
  have hD5 : DkBound 5 5 41 := DkBound_mono (freeze_schmid_step (by omega) hD4 hBSP) (by omega)
  have hD6 : DkBound 5 6 48 := DkBound_mono (freeze_schmid_step (by omega) hD5 hBSP) (by omega)
  have hD7 : DkBound 5 7 54 := DkBound_mono (freeze_schmid_step (by omega) hD6 hS6) (by omega)
  have hD8 : DkBound 5 8 (5 * 8 + 20) := DkBound_mono (freeze_schmid_step (by omega) hD7 hEta) (by omega)
  have hge8 := linear_stabilization (by omega) hD8 hEta (by omega)
  intro k hk
  rcases Decidable.em (k ≥ 8) with h8 | h8
  · exact hge8 k h8
  · have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact DkBound_mono (davenport_iff_D1 hD1) (by omega)
    · exact DkBound_mono hD2 (by omega)
    · exact DkBound_mono hD3 (by omega)
    · exact DkBound_mono hD4 (by omega)
    · exact DkBound_mono hD5 (by omega)
    · exact DkBound_mono hD6 (by omega)
    · exact DkBound_mono hD7 (by omega)

/-- Local bound for p = 7 with Theorem 3 (s_{<=8}(C_7^3) <= 87): D_k(C_7^3) <= 7*k + 32 for all k >= 1. -/
theorem local_Dk_p7_mq2 (hD1 : DavenportBound 7 19)
    (hD2 : DkBound 7 2 29) (hBSP : SLeBound 7 10 39)
    (hS8 : SLeBound 7 8 87) (hEta : SLeBound 7 7 97) :
    ∀ k, k ≥ 1 → DkBound 7 k (7 * k + 32) := by
  have ⟨_, hD3, hD4, hD5, hD6, hD7, _⟩ := bsp_ladder (p := 7) (by omega) (by decide) hD2 hBSP
  have hD8 : DkBound 7 8 87 := DkBound_mono (freeze_schmid_step (by omega) hD7 hS8) (by omega)
  have hD9 : DkBound 7 9 (7 * 9 + 32) := DkBound_mono (freeze_schmid_step (by omega) hD8 hS8) (by omega)
  have hge9 := linear_stabilization (by omega) hD9 hEta (by omega)
  intro k hk
  rcases Decidable.em (k ≥ 9) with h9 | h9
  · exact hge9 k h9
  · have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact DkBound_mono (davenport_iff_D1 hD1) (by omega)
    · exact DkBound_mono hD2 (by omega)
    · exact DkBound_mono hD3 (by omega)
    · exact DkBound_mono hD4 (by omega)
    · exact DkBound_mono hD5 (by omega)
    · exact DkBound_mono hD6 (by omega)
    · exact DkBound_mono hD7 (by omega)
    · exact DkBound_mono hD8 (by omega)

/-- Purely algebraic local bound for p = 7 (Theorem 1 only, no Reiher/Dickson): D_k(C_7^3) <= 7*k + 33. -/
theorem local_Dk_p7_pure (hD1 : DavenportBound 7 19)
    (hD2 : DkBound 7 2 29) (hBSP : SLeBound 7 10 39)
    (hS8 : SLeBound 7 8 89) (hEta : SLeBound 7 7 97) :
    ∀ k, k ≥ 1 → DkBound 7 k (7 * k + 33) := by
  have ⟨_, hD3, hD4, hD5, hD6, hD7, _⟩ := bsp_ladder (p := 7) (by omega) (by decide) hD2 hBSP
  have hD8 : DkBound 7 8 88 := DkBound_mono (freeze_schmid_step (by omega) hD7 hS8) (by omega)
  have hD9 : DkBound 7 9 (7 * 9 + 33) := DkBound_mono (freeze_schmid_step (by omega) hD8 hEta) (by omega)
  have hge9 := linear_stabilization (by omega) hD9 hEta (by omega)
  intro k hk
  rcases Decidable.em (k ≥ 9) with h9 | h9
  · exact hge9 k h9
  · have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact DkBound_mono (davenport_iff_D1 hD1) (by omega)
    · exact DkBound_mono hD2 (by omega)
    · exact DkBound_mono hD3 (by omega)
    · exact DkBound_mono hD4 (by omega)
    · exact DkBound_mono hD5 (by omega)
    · exact DkBound_mono hD6 (by omega)
    · exact DkBound_mono hD7 (by omega)
    · exact DkBound_mono hD8 (by omega)

/-- Local bound for p = 11 (Theorem 1): D_k(C_11^3) <= 11*k + 57 for all k >= 1. -/
theorem local_Dk_p11 (hD1 : DavenportBound 11 31)
    (hD2 : DkBound 11 2 47) (hBSP : SLeBound 11 16 63)
    (hSt : ∀ r, 2 * r + 3 ≤ 11 → SLeBound 11 (11 + r) (steinitz2Branch 11 r)) :
    ∀ k, k ≥ 1 → DkBound 11 k (11 * k + 57) := by
  have ⟨_, hD3, hD4, hD5, hD6, hD7, _⟩ := bsp_ladder (p := 11) (by omega) (by decide) hD2 hBSP
  have hD8 : DkBound 11 8 142 := DkBound_mono (freeze_schmid_step (by omega) hD7 (hSt 4 (by omega))) (by unfold steinitz2Branch; omega)
  have hD9 : DkBound 11 9 155 := DkBound_mono (freeze_schmid_step (by omega) hD8 (hSt 2 (by omega))) (by unfold steinitz2Branch; omega)
  have hD10 : DkBound 11 10 (11 * 10 + 57) := DkBound_mono (freeze_schmid_step (by omega) hD9 (hSt 1 (by omega))) (by unfold steinitz2Branch; omega)
  have hEta : SLeBound 11 11 173 := by simpa [steinitz2Branch] using hSt 0 (by omega)
  have hge10 := linear_stabilization (by omega) hD10 hEta (by omega)
  intro k hk
  rcases Decidable.em (k ≥ 10) with h10 | h10
  · exact hge10 k h10
  · have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact DkBound_mono (davenport_iff_D1 hD1) (by omega)
    · exact DkBound_mono hD2 (by omega)
    · exact DkBound_mono hD3 (by omega)
    · exact DkBound_mono hD4 (by omega)
    · exact DkBound_mono hD5 (by omega)
    · exact DkBound_mono hD6 (by omega)
    · exact DkBound_mono hD7 (by omega)
    · exact DkBound_mono hD8 (by omega)
    · exact DkBound_mono hD9 (by omega)

/-- Local bound for p = 13 (Theorem 1): D_k(C_13^3) <= 13*k + 69 for all k >= 1. -/
theorem local_Dk_p13 (hD1 : DavenportBound 13 37)
    (hD2 : DkBound 13 2 56) (hBSP : SLeBound 13 19 75)
    (hSt : ∀ r, 2 * r + 3 ≤ 13 → SLeBound 13 (13 + r) (steinitz2Branch 13 r)) :
    ∀ k, k ≥ 1 → DkBound 13 k (13 * k + 69) := by
  have ⟨_, hD3, hD4, hD5, hD6, hD7, _⟩ := bsp_ladder (p := 13) (by omega) (by decide) hD2 hBSP
  have hD8 : DkBound 13 8 169 := DkBound_mono (freeze_schmid_step (by omega) hD7 (hSt 5 (by omega))) (by unfold steinitz2Branch; omega)
  have hD9 : DkBound 13 9 185 := DkBound_mono (freeze_schmid_step (by omega) hD8 (hSt 3 (by omega))) (by unfold steinitz2Branch; omega)
  have hD10 : DkBound 13 10 (13 * 10 + 69) := DkBound_mono (freeze_schmid_step (by omega) hD9 (hSt 1 (by omega))) (by unfold steinitz2Branch; omega)
  have hEta : SLeBound 13 13 211 := by simpa [steinitz2Branch] using hSt 0 (by omega)
  have hge10 := linear_stabilization (by omega) hD10 hEta (by omega)
  intro k hk
  rcases Decidable.em (k ≥ 10) with h10 | h10
  · exact hge10 k h10
  · have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact DkBound_mono (davenport_iff_D1 hD1) (by omega)
    · exact DkBound_mono hD2 (by omega)
    · exact DkBound_mono hD3 (by omega)
    · exact DkBound_mono hD4 (by omega)
    · exact DkBound_mono hD5 (by omega)
    · exact DkBound_mono hD6 (by omega)
    · exact DkBound_mono hD7 (by omega)
    · exact DkBound_mono hD8 (by omega)
    · exact DkBound_mono hD9 (by omega)

end DavenportC53

