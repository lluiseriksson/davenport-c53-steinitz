/-
  DavenportC53/Defs.lean
  Standalone pure-Init Lean 4.36.0 definitions and foundational theorems for C_n^3:
    - Concrete finite abelian group C_n^3 = (Z/nZ)^3
    - Zero-sum, short zero-sum, and k-disjoint zero-sum predicates on sequences
    - Constructive proof of Freeze-Schmid Proposition 3.1: D_{k+1} <= max(D_k + L, s_{<=L} - 1)
    - Constructive Linear Stabilization: D_k(C_p^3) <= p*k + A for all k >= k0
    - Constructive Inductive Method: D(C_{p*m}^3) <= D_{D(C_m^3)}(C_p^3)
    - Constructive Lower Bound: D(C_n^3) >= 3n - 2 for all n >= 1
-/

namespace DavenportC53

attribute [-simp] Nat.right_eq_add

structure Vec3 (n : Nat) where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq, Repr

def sumCoord {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: t => f a + sumCoord f t

def sumRange (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumRange g k + g k

theorem sumCoord_append {α : Type} (f : α → Nat) (l1 l2 : List α) :
    sumCoord f (l1 ++ l2) = sumCoord f l1 + sumCoord f l2 := by
  induction l1 with
  | nil => simp [sumCoord]
  | cons a t ih => simp [sumCoord, ih, Nat.add_assoc]

theorem sumRange_congr {g1 g2 : Nat → Nat} (k : Nat) (h : ∀ i, i < k → g1 i = g2 i) :
    sumRange g1 k = sumRange g2 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumRange_zero (k : Nat) : sumRange (fun _ => 0) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [sumRange, ih]

theorem sumRange_add (g1 g2 : Nat → Nat) (k : Nat) :
    sumRange (fun i => g1 i + g2 i) k = sumRange g1 k + sumRange g2 k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumRange, ih]; omega

theorem sumRange_mul (p : Nat) (g : Nat → Nat) (k : Nat) :
    sumRange (fun i => p * g i) k = p * sumRange g k := by
  induction k with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih, Nat.mul_add]

theorem sumRange_le {g1 g2 : Nat → Nat} (k : Nat) (h : ∀ i, i < k → g1 i ≤ g2 i) :
    sumRange g1 k ≤ sumRange g2 k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumRange]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumRange_mod_zero (n : Nat) (g : Nat → Nat) (k : Nat)
    (hg : ∀ i, i < k → g i % n = 0) :
    sumRange g k % n = 0 := by
  induction k with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange]
    rw [Nat.add_mod, ih (fun i hi => hg i (Nat.lt_succ_of_lt hi)), hg k (Nat.lt_succ_self k)]
    simp

theorem sumCoord_ones {α : Type} (l : List α) : sumCoord (fun _ => 1) l = l.length := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp [sumCoord, ih]; omega

namespace Vec3

def zero (n : Nat) : Vec3 n := ⟨0, 0, 0⟩

def add {n : Nat} (a b : Vec3 n) : Vec3 n :=
  ⟨(a.x + b.x) % n, (a.y + b.y) % n, (a.z + b.z) % n⟩

def neg {n : Nat} (a : Vec3 n) : Vec3 n :=
  ⟨(n - a.x % n) % n, (n - a.y % n) % n, (n - a.z % n) % n⟩

def isZero {n : Nat} (a : Vec3 n) : Prop :=
  a.x % n = 0 ∧ a.y % n = 0 ∧ a.z % n = 0

instance {n : Nat} (a : Vec3 n) : Decidable (isZero a) :=
  inferInstanceAs (Decidable (a.x % n = 0 ∧ a.y % n = 0 ∧ a.z % n = 0))

def sum {n : Nat} : List (Vec3 n) → Vec3 n
  | [] => zero n
  | a :: l => add a (sum l)

theorem sum_x {n : Nat} (l : List (Vec3 n)) :
    (sum l).x % n = sumCoord (fun a => a.x) l % n := by
  induction l with
  | nil => simp [sum, zero, sumCoord]
  | cons a t ih =>
    simp only [sum, add, sumCoord]
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_refl n), Nat.add_mod, ih, ← Nat.add_mod]

theorem sum_y {n : Nat} (l : List (Vec3 n)) :
    (sum l).y % n = sumCoord (fun a => a.y) l % n := by
  induction l with
  | nil => simp [sum, zero, sumCoord]
  | cons a t ih =>
    simp only [sum, add, sumCoord]
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_refl n), Nat.add_mod, ih, ← Nat.add_mod]

theorem sum_z {n : Nat} (l : List (Vec3 n)) :
    (sum l).z % n = sumCoord (fun a => a.z) l % n := by
  induction l with
  | nil => simp [sum, zero, sumCoord]
  | cons a t ih =>
    simp only [sum, add, sumCoord]
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_refl n), Nat.add_mod, ih, ← Nat.add_mod]

theorem add_neg_self_mod {n : Nat} (hn : n > 0) (a : Nat) :
    (a + (n - a % n) % n) % n = 0 := by
  have hlt : a % n < n := Nat.mod_lt a hn
  have h1 : (a + (n - a % n) % n) % n = (a % n + (n - a % n)) % n := by
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl n), ← Nat.add_mod, Nat.add_mod (a % n),
        Nat.mod_mod_of_dvd _ (Nat.dvd_refl n), ← Nat.add_mod]
  rw [h1, Nat.add_sub_of_le (Nat.le_of_lt hlt), Nat.mod_self]

theorem sum_cons_neg_isZero {n : Nat} (hn : n > 0) (S : List (Vec3 n)) :
    isZero (sum (neg (sum S) :: S)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_x]; simp only [sumCoord, neg]
    rw [Nat.add_comm, Nat.add_mod, ← sum_x, ← Nat.add_mod]; exact add_neg_self_mod hn (sum S).x
  · rw [sum_y]; simp only [sumCoord, neg]
    rw [Nat.add_comm, Nat.add_mod, ← sum_y, ← Nat.add_mod]; exact add_neg_self_mod hn (sum S).y
  · rw [sum_z]; simp only [sumCoord, neg]
    rw [Nat.add_comm, Nat.add_mod, ← sum_z, ← Nat.add_mod]; exact add_neg_self_mod hn (sum S).z

end Vec3

def select {α : Type} : List Bool → List α → List α
  | [], _ => []
  | _, [] => []
  | true :: bs, a :: l => a :: select bs l
  | false :: bs, _ :: l => select bs l

def invertMask : List Bool → List Bool
  | [] => []
  | b :: bs => (!b) :: invertMask bs

theorem select_plus_invert_length {α : Type} (bs : List Bool) (l : List α)
    (hlen : bs.length = l.length) :
    (select bs l).length + (select (invertMask bs) l).length = l.length := by
  induction bs generalizing l with
  | nil => cases l with | nil => rfl | cons _ _ => simp at hlen
  | cons b bt ih =>
    cases l with
    | nil => simp at hlen
    | cons a lt =>
      have h' := ih lt (Nat.succ.inj hlen)
      cases b <;> simp [select, invertMask] <;> omega

theorem sumCoord_select_plus_invert {α : Type} (f : α → Nat) (bs : List Bool) (l : List α)
    (hlen : bs.length = l.length) :
    sumCoord f (select bs l) + sumCoord f (select (invertMask bs) l) = sumCoord f l := by
  induction bs generalizing l with
  | nil => cases l with | nil => rfl | cons _ _ => simp at hlen
  | cons b bt ih =>
    cases l with
    | nil => simp at hlen
    | cons a lt =>
      have h' := ih lt (Nat.succ.inj hlen)
      cases b <;> simp [select, invertMask, sumCoord] <;> omega

theorem sum_select_plus_invert_isZero {n : Nat} (bs : List Bool) (l : List (Vec3 n))
    (hlen : bs.length = l.length)
    (hall : Vec3.isZero (Vec3.sum l)) (hsub : Vec3.isZero (Vec3.sum (select bs l))) :
    Vec3.isZero (Vec3.sum (select (invertMask bs) l)) := by
  rcases hall with ⟨hx, hy, hz⟩
  rcases hsub with ⟨hx1, hy1, hz1⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Vec3.sum_x] at hx hx1 ⊢
    rw [← sumCoord_select_plus_invert (fun a => a.x) bs l hlen, Nat.add_mod, hx1] at hx
    simpa [Nat.mod_mod_of_dvd _ (Nat.dvd_refl n)] using hx
  · rw [Vec3.sum_y] at hy hy1 ⊢
    rw [← sumCoord_select_plus_invert (fun a => a.y) bs l hlen, Nat.add_mod, hy1] at hy
    simpa [Nat.mod_mod_of_dvd _ (Nat.dvd_refl n)] using hy
  · rw [Vec3.sum_z] at hz hz1 ⊢
    rw [← sumCoord_select_plus_invert (fun a => a.z) bs l hlen, Nat.add_mod, hz1] at hz
    simpa [Nat.mod_mod_of_dvd _ (Nat.dvd_refl n)] using hz

def HasZeroSum {n : Nat} (S : List (Vec3 n)) : Prop :=
  ∃ bs : List Bool, bs.length = S.length ∧ (select bs S).length ≥ 1 ∧ Vec3.isZero (Vec3.sum (select bs S))

def HasShortZeroSum {n : Nat} (L : Nat) (S : List (Vec3 n)) : Prop :=
  ∃ bs : List Bool, bs.length = S.length ∧ 1 ≤ (select bs S).length ∧
    (select bs S).length ≤ L ∧ Vec3.isZero (Vec3.sum (select bs S))

def selectColor {α : Type} (c : Nat) : List Nat → List α → List α
  | [], _ => []
  | _, [] => []
  | col :: cs, a :: l => if col = c then a :: selectColor c cs l else selectColor c cs l

def HasDisjointZeroSums {n : Nat} (k : Nat) (S : List (Vec3 n)) : Prop :=
  ∃ cols : List Nat, cols.length = S.length ∧
    ∀ c : Nat, 1 ≤ c → c ≤ k →
      (selectColor c cols S).length ≥ 1 ∧ Vec3.isZero (Vec3.sum (selectColor c cols S))

def DavenportBound (n B : Nat) : Prop :=
  ∀ S : List (Vec3 n), S.length ≥ B → HasZeroSum S

def DkBound (n k B : Nat) : Prop :=
  ∀ S : List (Vec3 n), S.length ≥ B → HasDisjointZeroSums k S

def SLeBound (n L B : Nat) : Prop :=
  ∀ S : List (Vec3 n), S.length ≥ B → HasShortZeroSum L S

def maskToColors : List Bool → List Nat
  | [] => []
  | true :: bs => 1 :: maskToColors bs
  | false :: bs => 0 :: maskToColors bs

theorem maskToColors_length (bs : List Bool) : (maskToColors bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bt ih => cases b <;> simp [maskToColors, ih]

theorem selectColor_maskToColors {α : Type} (bs : List Bool) (S : List α) :
    selectColor 1 (maskToColors bs) S = select bs S := by
  induction bs generalizing S with
  | nil => simp [maskToColors, selectColor, select]
  | cons b bt ih =>
    cases S with
    | nil => cases b <;> rfl
    | cons a t => cases b <;> simp [maskToColors, selectColor, select, ih t]

theorem davenport_iff_D1 {n B : Nat} (h : DavenportBound n B) : DkBound n 1 B := by
  intro S hlen
  rcases h S hlen with ⟨bs, hbs, hne, hz⟩
  refine ⟨maskToColors bs, by rw [maskToColors_length, hbs], ?_⟩
  intro c hc1 hc2
  have hce : c = 1 := Nat.le_antisymm hc2 hc1
  subst hce
  rw [selectColor_maskToColors]
  exact ⟨hne, hz⟩

theorem DkBound_mono {n k B1 B2 : Nat} (h : DkBound n k B1) (hle : B1 ≤ B2) : DkBound n k B2 :=
  fun S hS => h S (Nat.le_trans hle hS)

theorem DavenportBound_mono {n B1 B2 : Nat} (h : DavenportBound n B1) (hle : B1 ≤ B2) : DavenportBound n B2 :=
  fun S hS => h S (Nat.le_trans hle hS)

theorem SLeBound_mono_L {n L1 L2 B : Nat} (h : SLeBound n L1 B) (hle : L1 ≤ L2) : SLeBound n L2 B := by
  intro S hS
  rcases h S hS with ⟨bs, hbs, h1, h2, hz⟩
  exact ⟨bs, hbs, h1, Nat.le_trans h2 hle, hz⟩

def mergeColors (k : Nat) : List Bool → List Nat → List Nat
  | [], _ => []
  | true :: bs, cs => (k + 1) :: mergeColors k bs cs
  | false :: bs, [] => 0 :: mergeColors k bs []
  | false :: bs, c :: cs => c :: mergeColors k bs cs

theorem mergeColors_length (k : Nat) (bs : List Bool) (cs : List Nat) :
    (mergeColors k bs cs).length = bs.length := by
  induction bs generalizing cs with
  | nil => rfl
  | cons b bt ih =>
    cases b with
    | true => simp [mergeColors, ih]
    | false => cases cs <;> simp [mergeColors, ih]

theorem selectColor_merge_top {α : Type} (k : Nat) (bs : List Bool) (cs : List Nat) (S : List α)
    (hcs : ∀ c ∈ cs, c ≤ k) :
    selectColor (k + 1) (mergeColors k bs cs) S = select bs S := by
  induction bs generalizing cs S with
  | nil => simp [mergeColors, selectColor, select]
  | cons b bt ih =>
    cases S with
    | nil => cases b <;> cases cs <;> rfl
    | cons a t =>
      cases b with
      | true => simp [mergeColors, selectColor, select, ih cs t hcs]
      | false =>
        cases cs with
        | nil =>
          simp [mergeColors, selectColor, select, ih [] t (by simp)]
        | cons c ct =>
          have hck : c ≤ k := hcs c (List.mem_cons_self ..)
          have hne : ¬ (c = k + 1) := by omega
          have hct : ∀ x ∈ ct, x ≤ k := fun x hx => hcs x (List.mem_cons_of_mem c hx)
          simp [mergeColors, selectColor, select, hne, ih ct t hct]

theorem selectColor_merge_sub {α : Type} (k c : Nat) (_hc1 : 1 ≤ c) (hck : c ≤ k)
    (bs : List Bool) (cs : List Nat) (S : List α)
    (hlen : cs.length = (select (invertMask bs) S).length) :
    selectColor c (mergeColors k bs cs) S = selectColor c cs (select (invertMask bs) S) := by
  induction bs generalizing cs S with
  | nil => cases cs <;> rfl
  | cons b bt ih =>
    cases S with
    | nil => cases b <;> cases cs <;> rfl
    | cons a t =>
      cases b with
      | true =>
        have hne : ¬ (k + 1 = c) := by omega
        simp only [mergeColors, selectColor, invertMask, Bool.not_true, select, hne, ↓reduceIte]
        exact ih cs t hlen
      | false =>
        simp only [invertMask, Bool.not_false, select, List.length_cons] at hlen
        cases cs with
        | nil => simp at hlen
        | cons col ct =>
          simp only [mergeColors, selectColor, invertMask, Bool.not_false, select]
          split
          · exact congrArg (a :: ·) (ih ct t (Nat.succ.inj hlen))
          · exact ih ct t (Nat.succ.inj hlen)

def embedColors : List Bool → List Nat → List Nat
  | [], _ => []
  | true :: bs, cs => 0 :: embedColors bs cs
  | false :: bs, [] => 0 :: embedColors bs []
  | false :: bs, c :: cs => c :: embedColors bs cs

theorem embedColors_length (bs : List Bool) (cs : List Nat) :
    (embedColors bs cs).length = bs.length := by
  induction bs generalizing cs with
  | nil => rfl
  | cons b bt ih =>
    cases b with
    | true => simp [embedColors, ih]
    | false => cases cs <;> simp [embedColors, ih]

theorem selectColor_embed {α : Type} (c : Nat) (hc1 : 1 ≤ c)
    (bs : List Bool) (cs : List Nat) (S : List α)
    (hlen : cs.length = (select (invertMask bs) S).length) :
    selectColor c (embedColors bs cs) S = selectColor c cs (select (invertMask bs) S) := by
  induction bs generalizing cs S with
  | nil => cases cs <;> rfl
  | cons b bt ih =>
    cases S with
    | nil => cases b <;> cases cs <;> rfl
    | cons a t =>
      cases b with
      | true =>
        have hne : ¬ (0 = c) := by omega
        simp only [embedColors, selectColor, hne, ↓reduceIte,
                   invertMask, Bool.not_true, select]
        exact ih cs t hlen
      | false =>
        simp only [invertMask, Bool.not_false, select, List.length_cons] at hlen
        cases cs with
        | nil => simp at hlen
        | cons col ct =>
          simp only [embedColors, selectColor, invertMask, Bool.not_false, select]
          split
          · exact congrArg (a :: ·) (ih ct t (Nat.succ.inj hlen))
          · exact ih ct t (Nat.succ.inj hlen)

def clampColors (k : Nat) : List Nat → List Nat
  | [] => []
  | c :: cs => (if c ≤ k then c else 0) :: clampColors k cs

theorem clampColors_length (k : Nat) (cs : List Nat) : (clampColors k cs).length = cs.length := by
  induction cs with
  | nil => rfl
  | cons _ ct ih => simp [clampColors, ih]

theorem clampColors_le (k : Nat) (cs : List Nat) : ∀ c ∈ clampColors k cs, c ≤ k := by
  induction cs with
  | nil => intro c hc; simp [clampColors] at hc
  | cons x xt ih =>
    intro c hc
    simp only [clampColors, List.mem_cons] at hc
    rcases hc with rfl | hmem
    · split <;> omega
    · exact ih c hmem

theorem selectColor_clamp {α : Type} (k c : Nat) (hc1 : 1 ≤ c) (hck : c ≤ k)
    (cs : List Nat) (S : List α) :
    selectColor c (clampColors k cs) S = selectColor c cs S := by
  induction cs generalizing S with
  | nil => rfl
  | cons col ct ih =>
    cases S with
    | nil => rfl
    | cons a t =>
      simp only [clampColors, selectColor]
      rcases Decidable.em (col ≤ k) with hle | hle
      · simp [hle, ih t]
      · have hne1 : ¬ (0 = c) := by omega
        have hne2 : ¬ (col = c) := by omega
        simp [hle, hne1, hne2, ih t]

theorem sumCoord_colors_split {α : Type} (f : α → Nat) (k : Nat) (cs : List Nat) (S : List α)
    (hlen : cs.length = S.length) (hle : ∀ c ∈ cs, c ≤ k) :
    sumCoord f (selectColor 0 cs S) +
    sumRange (fun i => sumCoord f (selectColor (i + 1) cs S)) k =
    sumCoord f S := by
  induction cs generalizing S with
  | nil =>
    cases S with
    | nil =>
      simp only [selectColor, sumCoord, Nat.zero_add]
      exact sumRange_zero k
    | cons _ _ => simp at hlen
  | cons col ct ih =>
    cases S with
    | nil => simp at hlen
    | cons a t =>
      have hlen' : ct.length = t.length := Nat.succ.inj hlen
      have hct : ∀ x ∈ ct, x ≤ k := fun x hx => hle x (List.mem_cons_of_mem col hx)
      have hcol : col ≤ k := hle col (List.mem_cons_self ..)
      have hbase := ih t hlen' hct
      have hinc : ∀ m, sumRange (fun i => sumCoord f (selectColor (i + 1) (col :: ct) (a :: t))) m =
          (if 1 ≤ col ∧ col ≤ m then f a else 0) +
          sumRange (fun i => sumCoord f (selectColor (i + 1) ct t)) m := by
        intro m; induction m with
        | zero =>
          simp only [sumRange, Nat.add_zero]
          have hno : ¬ (1 ≤ col ∧ col ≤ 0) := fun h => by omega
          simp only [hno, ↓reduceIte]
        | succ m ihm =>
          simp only [sumRange, ihm]
          rcases Decidable.em (col = m + 1) with heq | heq
          · subst heq
            have h1 : (if 1 ≤ m + 1 ∧ m + 1 ≤ m + 1 then f a else 0) = f a :=
              ite_eq_left ⟨Nat.succ_pos m, Nat.le_refl _⟩
            have h2 : (if 1 ≤ m + 1 ∧ m + 1 ≤ m then f a else 0) = 0 :=
              ite_eq_right (fun h => by omega)
            simp only [selectColor, ↓reduceIte, sumCoord]
            rw [h1, h2]; omega
          · have hite : (if 1 ≤ col ∧ col ≤ m + 1 then f a else 0) =
                        (if 1 ≤ col ∧ col ≤ m then f a else 0) := by
              rcases Decidable.em (1 ≤ col ∧ col ≤ m + 1) with h1 | h1 <;>
              rcases Decidable.em (1 ≤ col ∧ col ≤ m) with h2 | h2
              · simp only [h1, h2]
              · exact False.elim (h2 ⟨h1.1, Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h1.2 heq)⟩)
              · exact False.elim (h1 ⟨h2.1, Nat.le_succ_of_le h2.2⟩)
              · simp only [h1, h2, ↓reduceIte]
            simp only [selectColor, heq, ↓reduceIte]
            rw [hite]; omega
      rw [hinc k]
      rcases Decidable.em (col = 0) with h0 | h0
      · subst h0
        have hno : ¬ (1 ≤ 0 ∧ 0 ≤ k) := fun h => by omega
        simp only [selectColor, hno, ↓reduceIte, sumCoord]
        omega
      · have hyes : (if 1 ≤ col ∧ col ≤ k then f a else 0) = f a :=
          ite_eq_left ⟨by omega, hcol⟩
        simp only [selectColor, h0, ↓reduceIte, sumCoord]
        rw [hyes]; omega

theorem freeze_schmid_step {n k L Dk SL : Nat} (hn : n > 0)
    (hDk : DkBound n k Dk) (hSL : SLeBound n L SL) :
    DkBound n (k + 1) (max (Dk + L) (SL - 1)) := by
  intro S hlen
  let T : List (Vec3 n) := Vec3.neg (Vec3.sum S) :: S
  have hTlen : T.length ≥ SL := by
    have h1 : S.length ≥ SL - 1 := Nat.le_trans (Nat.le_max_right _ _) hlen
    simp only [T, List.length_cons]; omega
  rcases hSL T hTlen with ⟨bs, hbs, hne, hleL, hzero⟩
  cases bs with
  | nil => simp [T] at hbs
  | cons b0 bt =>
    have hbt : bt.length = S.length := Nat.succ.inj hbs
    cases b0 with
    | false =>
      have hA_eq : select (false :: bt) T = select bt S := rfl
      rw [hA_eq] at hne hleL hzero
      let R := select (invertMask bt) S
      have hRlen : R.length ≥ Dk := by
        have hsum := select_plus_invert_length bt S hbt
        have hSge : S.length ≥ Dk + L := Nat.le_trans (Nat.le_max_left _ _) hlen
        dsimp only [R]; omega
      rcases hDk R hRlen with ⟨cs, hcs_len, hcs_ok⟩
      let cs' := clampColors k cs
      refine ⟨mergeColors k bt cs', by rw [mergeColors_length, hbt], ?_⟩
      intro c hc1 hck1
      rcases Decidable.em (c = k + 1) with htop | htop
      · subst htop
        rw [selectColor_merge_top k bt cs' S (clampColors_le k cs)]
        exact ⟨hne, hzero⟩
      · have hck : c ≤ k := by omega
        rw [selectColor_merge_sub k c hc1 hck bt cs' S (by rw [clampColors_length, hcs_len])]
        rw [selectColor_clamp k c hc1 hck cs R]
        exact hcs_ok c hc1 hck
    | true =>
      have hTzero : Vec3.isZero (Vec3.sum T) := Vec3.sum_cons_neg_isZero hn S
      have hinv := sum_select_plus_invert_isZero (true :: bt) T hbs hTzero hzero
      have hB_eq : select (invertMask (true :: bt)) T = select (invertMask bt) S := rfl
      rw [hB_eq] at hinv
      let B := select (invertMask bt) S
      have hBlen : B.length ≥ Dk + 1 := by
        have hsum := select_plus_invert_length bt S hbt
        have hSge : S.length ≥ Dk + L := Nat.le_trans (Nat.le_max_left _ _) hlen
        have hA_len : (select (true :: bt) T).length = (select bt S).length + 1 := by simp [T, select]
        dsimp only [B]; omega
      cases hB_cases : B with
      | nil => rw [hB_cases] at hBlen; simp at hBlen
      | cons x B' =>
        have hB'len : B'.length ≥ Dk := by rw [hB_cases, List.length_cons] at hBlen; omega
        rcases hDk B' hB'len with ⟨cs, hcs_len, hcs_ok⟩
        let cs' := clampColors k cs
        let csB : List Nat := (0 :: cs').map (fun c => if c = 0 then k + 1 else c)
        have hcsB_len : csB.length = B.length := by
          rw [hB_cases]; simp [csB, cs', clampColors_length, hcs_len]
        refine ⟨embedColors bt csB, by rw [embedColors_length, hbt], ?_⟩
        intro c hc1 hck1
        rw [selectColor_embed c hc1 bt csB S hcsB_len]
        change (selectColor c csB B).length ≥ 1 ∧ Vec3.isZero (Vec3.sum (selectColor c csB B))
        rw [hB_cases]
        rcases Decidable.em (c = k + 1) with htop | htop
        · subst htop
          have hsel0 : selectColor (k + 1) csB (x :: B') = x :: selectColor 0 cs' B' := by
            have hmap : ∀ cl (L0 : List (Vec3 n)), (∀ u ∈ cl, u ≤ k) →
                selectColor (k + 1) (cl.map (fun u => if u = 0 then k + 1 else u)) L0 = selectColor 0 cl L0 := by
              intro cl; induction cl with
              | nil => intro L0 _; rfl
              | cons u ut ih =>
                intro L0 hu; cases L0 with
                | nil => rfl
                | cons a t =>
                  have hu0 := hu u (List.mem_cons_self ..)
                  have hut : ∀ y ∈ ut, y ≤ k := fun y hy => hu y (List.mem_cons_of_mem u hy)
                  rcases Decidable.em (u = 0) with hz | hz
                  · subst hz
                    simp only [List.map_cons, ↓reduceIte, selectColor]
                    exact congrArg (a :: ·) (ih t hut)
                  · have hnek : ¬ (u = k + 1) := by omega
                    simp only [List.map_cons, hz, hnek, ↓reduceIte, selectColor]
                    exact ih t hut
            simp only [csB, List.map_cons, ↓reduceIte, selectColor]
            exact congrArg (x :: ·) (hmap cs' B' (clampColors_le k cs))
          rw [hsel0]
          refine ⟨by simp, ?_⟩
          have h0eq : x :: selectColor 0 cs' B' = selectColor 0 (0 :: cs') (x :: B') := rfl
          rw [h0eq]
          have hcs0_len : (0 :: cs').length = (x :: B').length := by simp [cs', clampColors_length, hcs_len]
          have hcs0_le : ∀ u ∈ (0 :: cs'), u ≤ k := by
            intro u hu; cases List.mem_cons.mp hu with
            | inl heq => subst heq; exact Nat.zero_le k
            | inr hmem => exact clampColors_le k cs u hmem
          have hBzero : Vec3.isZero (Vec3.sum (x :: B')) := by rw [← hB_cases]; exact hinv
          rcases hBzero with ⟨hBx, hBy, hBz⟩
          have hcol_ok : ∀ i, i < k → Vec3.isZero (Vec3.sum (selectColor (i + 1) (0 :: cs') (x :: B'))) := by
            intro i hi
            have hne : ¬ (0 = i + 1) := by omega
            simp only [selectColor, hne, ↓reduceIte]
            rw [selectColor_clamp k (i + 1) (Nat.succ_pos i) hi cs B']
            exact (hcs_ok (i + 1) (Nat.succ_pos i) hi).2
          refine ⟨?_, ?_, ?_⟩
          · have hsp := sumCoord_colors_split (fun v : Vec3 n => v.x) k (0 :: cs') (x :: B') hcs0_len hcs0_le
            have hr0 := sumRange_mod_zero n (fun i => sumCoord (fun v => v.x) (selectColor (i + 1) (0 :: cs') (x :: B'))) k
              (fun i hi => by rw [← Vec3.sum_x]; exact (hcol_ok i hi).1)
            rw [Vec3.sum_x] at hBx ⊢
            rw [← hsp, Nat.add_mod, hr0] at hBx
            simpa [Nat.mod_mod_of_dvd _ (Nat.dvd_refl n)] using hBx
          · have hsp := sumCoord_colors_split (fun v : Vec3 n => v.y) k (0 :: cs') (x :: B') hcs0_len hcs0_le
            have hr0 := sumRange_mod_zero n (fun i => sumCoord (fun v => v.y) (selectColor (i + 1) (0 :: cs') (x :: B'))) k
              (fun i hi => by rw [← Vec3.sum_y]; exact (hcol_ok i hi).2.1)
            rw [Vec3.sum_y] at hBy ⊢
            rw [← hsp, Nat.add_mod, hr0] at hBy
            simpa [Nat.mod_mod_of_dvd _ (Nat.dvd_refl n)] using hBy
          · have hsp := sumCoord_colors_split (fun v : Vec3 n => v.z) k (0 :: cs') (x :: B') hcs0_len hcs0_le
            have hr0 := sumRange_mod_zero n (fun i => sumCoord (fun v => v.z) (selectColor (i + 1) (0 :: cs') (x :: B'))) k
              (fun i hi => by rw [← Vec3.sum_z]; exact (hcol_ok i hi).2.2)
            rw [Vec3.sum_z] at hBz ⊢
            rw [← hsp, Nat.add_mod, hr0] at hBz
            simpa [Nat.mod_mod_of_dvd _ (Nat.dvd_refl n)] using hBz
        · have hck : c ≤ k := by omega
          have hne_top : ¬ (k + 1 = c) := by omega
          have hmap : ∀ cl (L0 : List (Vec3 n)),
              selectColor c (cl.map (fun u => if u = 0 then k + 1 else u)) L0 = selectColor c cl L0 := by
            intro cl; induction cl with
            | nil => intro L0; rfl
            | cons u ut ih =>
              intro L0; cases L0 with
              | nil => rfl
              | cons a t =>
                rcases Decidable.em (u = 0) with hz | hz
                · subst hz
                  have hne0 : ¬ (0 = c) := by omega
                  simp only [List.map_cons, ↓reduceIte, selectColor, hne_top, hne0]
                  exact ih t
                · simp only [List.map_cons, hz, ↓reduceIte, selectColor]
                  split
                  · exact congrArg (a :: ·) (ih t)
                  · exact ih t
          simp only [csB, List.map_cons, ↓reduceIte, selectColor, hne_top]
          rw [hmap cs' B', selectColor_clamp k c hc1 hck cs B']
          exact hcs_ok c hc1 hck

theorem linear_stabilization {p k0 A eta : Nat} (hp : p > 0)
    (hbase : DkBound p k0 (p * k0 + A)) (heta : SLeBound p p eta)
    (hstab : p * (k0 + 1) + A ≥ eta - 1) :
    ∀ k, k ≥ k0 → DkBound p k (p * k + A) := by
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simpa using hbase
  | succ d ih =>
    have hstep := freeze_schmid_step hp (ih (Nat.le_add_right k0 d)) heta
    have hle : max (p * (k0 + d) + A + p) (eta - 1) ≤ p * (k0 + (d + 1)) + A := by
      have h1 : p * (k0 + d) + A + p = p * (k0 + (d + 1)) + A := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
      have h2 : eta - 1 ≤ p * (k0 + (d + 1)) + A := by
        have hge : p * (k0 + 1) ≤ p * (k0 + (d + 1)) := Nat.mul_le_mul_left p (by omega)
        omega
      rw [h1]; exact Nat.max_le.mpr ⟨Nat.le_refl _, h2⟩
    have hfin := DkBound_mono hstep hle
    simpa [Nat.add_assoc] using hfin

/-- Constructive Inductive Method: D(C_{p*m}^3) <= D_{D(C_m^3)}(C_p^3). -/
theorem inductive_method {p m Bm B : Nat}
    (hDm : DavenportBound m Bm) (hDp : DkBound p Bm B) :
    DavenportBound (p * m) B := by
  intro S hlen
  let Sp : List (Vec3 p) := S.map (fun v => ⟨v.x % p, v.y % p, v.z % p⟩)
  have hSplen : Sp.length ≥ B := by simp [Sp]; exact hlen
  rcases hDp Sp hSplen with ⟨cols, hcols_len, hcols_ok⟩
  have hcols_S : cols.length = S.length := by simpa [Sp] using hcols_len
  let sumDivP (c : Nat) : Vec3 m :=
    let sc := selectColor c cols S
    ⟨sumCoord (fun v => v.x) sc / p,
     sumCoord (fun v => v.y) sc / p,
     sumCoord (fun v => v.z) sc / p⟩
  let Q : List (Vec3 m) := (List.range Bm).map (fun i => sumDivP (i + 1))
  have hQlen : Q.length ≥ Bm := by simp [Q]
  rcases hDm Q hQlen with ⟨qmask, hqlen, hqne, hqzero⟩
  have hqlen' : qmask.length = Bm := by simpa [Q] using hqlen
  let isActive (c : Nat) : Bool :=
    if 1 ≤ c ∧ c ≤ Bm then qmask.getD (c - 1) false else false
  let bigMask : List Bool := cols.map isActive
  have hbig_len : bigMask.length = S.length := by simp [bigMask, hcols_S]
  have hmap_sel : ∀ c (cl : List Nat) (L : List (Vec3 (p * m))),
      selectColor c cl (L.map (fun v => (⟨v.x % p, v.y % p, v.z % p⟩ : Vec3 p))) =
      (selectColor c cl L).map (fun v => (⟨v.x % p, v.y % p, v.z % p⟩ : Vec3 p)) := by
    intro c cl; induction cl with
    | nil => intro L; rfl
    | cons u ut ih =>
      intro L; cases L with
      | nil => rfl
      | cons a t => simp only [List.map_cons, selectColor]; split <;> simp [ih t]
  have hsum_map : ∀ (f : Vec3 (p * m) → Nat) (g : Vec3 p → Nat) (L : List (Vec3 (p * m))),
      (∀ v, g ⟨v.x % p, v.y % p, v.z % p⟩ = f v % p) →
      sumCoord g (L.map (fun v => (⟨v.x % p, v.y % p, v.z % p⟩ : Vec3 p))) % p =
      sumCoord f L % p := by
    intro f g L hfg; induction L with
    | nil => simp [sumCoord]
    | cons a t ih =>
      simp only [List.map_cons, sumCoord, hfg]
      rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl p), ih, ← Nat.add_mod]
  have hdiv : ∀ c, 1 ≤ c → c ≤ Bm →
      (selectColor c cols S).length ≥ 1 ∧
      sumCoord (fun v => v.x) (selectColor c cols S) % p = 0 ∧
      sumCoord (fun v => v.y) (selectColor c cols S) % p = 0 ∧
      sumCoord (fun v => v.z) (selectColor c cols S) % p = 0 := by
    intro c hc1 hcm
    obtain ⟨hnel, hzx, hzy, hzz⟩ := hcols_ok c hc1 hcm
    rw [hmap_sel] at hnel hzx hzy hzz
    refine ⟨by simpa using hnel, ?_, ?_, ?_⟩
    · rw [Vec3.sum_x] at hzx; rwa [hsum_map (fun v => v.x) (fun v => v.x) _ (fun _ => rfl)] at hzx
    · rw [Vec3.sum_y] at hzy; rwa [hsum_map (fun v => v.y) (fun v => v.y) _ (fun _ => rfl)] at hzy
    · rw [Vec3.sum_z] at hzz; rwa [hsum_map (fun v => v.z) (fun v => v.z) _ (fun _ => rfl)] at hzz
  have hdecomp : ∀ (f : Vec3 (p * m) → Nat) (cl : List Nat) (L : List (Vec3 (p * m))),
      cl.length = L.length →
      sumCoord f (select (cl.map isActive) L) =
      sumRange (fun i => if qmask.getD i false then sumCoord f (selectColor (i + 1) cl L) else 0) Bm := by
    intro f cl; induction cl with
    | nil =>
      intro L hl; cases L with
      | nil =>
        simp only [List.map_nil, select, sumCoord, selectColor]
        symm
        calc sumRange (fun i => if qmask.getD i false then 0 else 0) Bm
            = sumRange (fun _ => 0) Bm := sumRange_congr Bm (fun i _ => by cases qmask.getD i false <;> rfl)
          _ = 0 := sumRange_zero Bm
      | cons _ _ => simp at hl
    | cons u ut ih =>
      intro L hl; cases L with
      | nil => simp at hl
      | cons a t =>
        have hbase := ih t (Nat.succ.inj hl)
        have hstep : ∀ r, sumRange (fun i => if qmask.getD i false then sumCoord f (selectColor (i + 1) (u :: ut) (a :: t)) else 0) r =
            (if (1 ≤ u ∧ u ≤ r) ∧ qmask.getD (u - 1) false then f a else 0) +
            sumRange (fun i => if qmask.getD i false then sumCoord f (selectColor (i + 1) ut t) else 0) r := by
          intro r; induction r with
          | zero =>
            simp only [sumRange, Nat.add_zero]
            have hno : ¬ ((1 ≤ u ∧ u ≤ 0) ∧ qmask.getD (u - 1) false = true) := fun h => by
              have := h.1; omega
            simp only [hno, ↓reduceIte]
          | succ r ihr =>
            simp only [sumRange, ihr]
            rcases Decidable.em (u = r + 1) with heq | heq
            · subst heq
              have hsub : r + 1 - 1 = r := by omega
              simp only [selectColor, ↓reduceIte, sumCoord, hsub]
              cases qmask.getD r false
              · simp only [Bool.false_eq_true, and_false, ↓reduceIte, Nat.add_zero, Nat.zero_add]
              · have hyes : (if (1 ≤ r + 1 ∧ r + 1 ≤ r + 1) ∧ true = true then f a else 0) = f a :=
                  ite_eq_left ⟨⟨Nat.succ_pos r, Nat.le_refl _⟩, rfl⟩
                have hno : (if (1 ≤ r + 1 ∧ r + 1 ≤ r) ∧ true = true then f a else 0) = 0 :=
                  ite_eq_right (fun h => by have := h.1; omega)
                rw [hyes, hno]; simp only [↓reduceIte]; omega
            · have hite : (if (1 ≤ u ∧ u ≤ r + 1) ∧ qmask.getD (u - 1) false = true then f a else 0) =
                          (if (1 ≤ u ∧ u ≤ r) ∧ qmask.getD (u - 1) false = true then f a else 0) := by
                rcases Decidable.em ((1 ≤ u ∧ u ≤ r + 1) ∧ qmask.getD (u - 1) false = true) with h1 | h1 <;>
                rcases Decidable.em ((1 ≤ u ∧ u ≤ r) ∧ qmask.getD (u - 1) false = true) with h2 | h2
                · simp only [h1, h2]
                · exact False.elim (h2 ⟨⟨h1.1.1, Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h1.1.2 heq)⟩, h1.2⟩)
                · exact False.elim (h1 ⟨⟨h2.1.1, Nat.le_succ_of_le h2.1.2⟩, h2.2⟩)
                · simp only [h1, h2, ↓reduceIte]
              simp only [selectColor, heq, ↓reduceIte]
              rw [hite]; omega
        rw [hstep Bm, ← hbase]
        simp only [List.map_cons, isActive]
        rcases Decidable.em (1 ≤ u ∧ u ≤ Bm) with h1 | h1
        · cases qmask.getD (u - 1) false
          · simp [h1, select]
          · simp [h1, select, sumCoord]
        · simp [h1, select]
  have hQ_sum : ∀ (g : Vec3 m → Nat) (qs : List Bool) (k : Nat),
      qs.length = k →
      sumCoord g (select qs ((List.range k).map (fun i => sumDivP (i + 1)))) =
      sumRange (fun i => if qs.getD i false then g (sumDivP (i + 1)) else 0) k := by
    intro g qs k hlen_q
    suffices hgen : ∀ (off : Nat) (l : List Bool),
        sumCoord g (select l ((List.range l.length).map (fun i => sumDivP (off + i + 1)))) =
        sumRange (fun i => if l.getD i false then g (sumDivP (off + i + 1)) else 0) l.length by
      subst hlen_q; simpa using hgen 0 qs
    intro off l; induction l generalizing off with
    | nil => rfl
    | cons b bt ih =>
      simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      have hcomp : ((fun i => sumDivP (off + i + 1)) ∘ Nat.succ) = (fun i => sumDivP (off + 1 + i + 1)) := by
        funext i; simp only [Function.comp_apply]; congr 1; omega
      rw [hcomp]
      have hshift : ∀ r (F : Nat → Nat),
          sumRange F (r + 1) = F 0 + sumRange (fun i => F (i + 1)) r := by
        intro r F; induction r with
        | zero => simp [sumRange]
        | succ r ihr =>
          change sumRange F (r + 1) + F (r + 1) = F 0 + (sumRange (fun i => F (i + 1)) r + F (r + 1))
          rw [ihr, Nat.add_assoc]
      rw [hshift bt.length]
      have htail : sumRange (fun i => if (b :: bt).getD (i + 1) false then g (sumDivP (off + (i + 1) + 1)) else 0) bt.length =
          sumRange (fun i => if bt.getD i false then g (sumDivP (off + 1 + i + 1)) else 0) bt.length := by
        refine sumRange_congr bt.length (fun i _ => ?_)
        have hget : (b :: bt).getD (i + 1) false = bt.getD i false := rfl
        have hidx : off + (i + 1) + 1 = off + 1 + i + 1 := by omega
        rw [hget, hidx]
      rw [htail, ← ih (off + 1)]
      cases b <;> simp [select, sumCoord]
  have hbig_ne : (select bigMask S).length ≥ 1 := by
    rw [← sumCoord_ones, hdecomp (fun _ => 1) cols S hcols_S]
    rw [← sumCoord_ones] at hqne
    change sumCoord (fun _ => 1) (select qmask ((List.range Bm).map (fun i => sumDivP (i + 1)))) ≥ 1 at hqne
    rw [hQ_sum (fun _ => 1) qmask Bm hqlen'] at hqne
    have hle := sumRange_le Bm (g1 := fun i => if qmask.getD i false then 1 else 0)
      (g2 := fun i => if qmask.getD i false then sumCoord (fun _ => 1) (selectColor (i + 1) cols S) else 0)
      (fun i hi => by
        cases qmask.getD i false with
        | false => exact Nat.le_refl 0
        | true =>
          simp only [↓reduceIte, sumCoord_ones]
          exact (hdiv (i + 1) (Nat.succ_pos i) hi).1)
    exact Nat.le_trans hqne hle
  have hcoord : ∀ (f : Vec3 (p * m) → Nat) (g : Vec3 m → Nat),
      (∀ i, i < Bm → sumCoord f (selectColor (i + 1) cols S) = p * g (sumDivP (i + 1))) →
      sumCoord g (select qmask Q) % m = 0 →
      sumCoord f (select bigMask S) % (p * m) = 0 := by
    intro f g hmul hgm
    rw [hdecomp f cols S hcols_S]
    have hcongr : sumRange (fun i => if qmask.getD i false then sumCoord f (selectColor (i + 1) cols S) else 0) Bm =
        sumRange (fun i => p * (if qmask.getD i false then g (sumDivP (i + 1)) else 0)) Bm := by
      refine sumRange_congr Bm (fun i hi => ?_)
      cases qmask.getD i false <;> simp [hmul i hi]
    rw [hcongr, sumRange_mul, ← hQ_sum g qmask Bm hqlen']
    rw [Nat.mul_mod_mul_left, hgm, Nat.mul_zero]
  rcases hqzero with ⟨hqx, hqy, hqz⟩
  rw [Vec3.sum_x] at hqx
  rw [Vec3.sum_y] at hqy
  rw [Vec3.sum_z] at hqz
  refine ⟨bigMask, hbig_len, hbig_ne, ?_, ?_, ?_⟩
  · rw [Vec3.sum_x]
    exact hcoord (fun v => v.x) (fun v => v.x)
      (fun i hi => by
        have hd := (hdiv (i + 1) (Nat.succ_pos i) hi).2.1
        simp only [sumDivP]
        have h := Nat.div_add_mod (sumCoord (fun v => v.x) (selectColor (i + 1) cols S)) p
        omega) hqx
  · rw [Vec3.sum_y]
    exact hcoord (fun v => v.y) (fun v => v.y)
      (fun i hi => by
        have hd := (hdiv (i + 1) (Nat.succ_pos i) hi).2.2.1
        simp only [sumDivP]
        have h := Nat.div_add_mod (sumCoord (fun v => v.y) (selectColor (i + 1) cols S)) p
        omega) hqy
  · rw [Vec3.sum_z]
    exact hcoord (fun v => v.z) (fun v => v.z)
      (fun i hi => by
        have hd := (hdiv (i + 1) (Nat.succ_pos i) hi).2.2.2
        simp only [sumDivP]
        have h := Nat.div_add_mod (sumCoord (fun v => v.z) (selectColor (i + 1) cols S)) p
        omega) hqz

/-- Lower bound D(C_n^3) >= 3n - 2: e1^(n-1) e2^(n-1) e3^(n-1) has length 3n - 3 and no nonempty zero-sum. -/
theorem davenport_lower_bound (n : Nat) (hn : n ≥ 1) :
    ¬ DavenportBound n (3 * n - 3) := by
  intro hD
  let e1 : Vec3 n := ⟨1, 0, 0⟩
  let e2 : Vec3 n := ⟨0, 1, 0⟩
  let e3 : Vec3 n := ⟨0, 0, 1⟩
  let S : List (Vec3 n) := List.replicate (n - 1) e1 ++ List.replicate (n - 1) e2 ++ List.replicate (n - 1) e3
  have hSlen : S.length ≥ 3 * n - 3 := by
    simp only [S, List.length_append, List.length_replicate]; omega
  rcases hD S hSlen with ⟨bs, _hbs, hne, hzx, hzy, hzz⟩
  rw [Vec3.sum_x] at hzx
  rw [Vec3.sum_y] at hzy
  rw [Vec3.sum_z] at hzz
  have hbound : ∀ (bl : List Bool) (L : List (Vec3 n)),
      (∀ v ∈ L, v.x + v.y + v.z = 1) →
      sumCoord (fun v => v.x) (select bl L) +
      sumCoord (fun v => v.y) (select bl L) +
      sumCoord (fun v => v.z) (select bl L) = (select bl L).length := by
    intro bl; induction bl with
    | nil => intro L _; rfl
    | cons b bt ih =>
      intro L hL; cases L with
      | nil => rfl
      | cons a t =>
        have ha := hL a (List.mem_cons_self ..)
        have ht : ∀ v ∈ t, v.x + v.y + v.z = 1 := fun v hv => hL v (List.mem_cons_of_mem a hv)
        cases b with
        | false => exact ih t ht
        | true => simp only [select, sumCoord, List.length_cons]; have := ih t ht; omega
  have hle_orig : ∀ (f : Vec3 n → Nat) (bl : List Bool) (L : List (Vec3 n)),
      sumCoord f (select bl L) ≤ sumCoord f L := by
    intro f bl; induction bl with
    | nil => intro L; exact Nat.zero_le _
    | cons b bt ih =>
      intro L; cases L with
      | nil => exact Nat.le_refl 0
      | cons a t =>
        cases b with
        | false => simp only [select, sumCoord]; exact Nat.le_trans (ih t) (Nat.le_add_left _ _)
        | true => simp only [select, sumCoord]; exact Nat.add_le_add_left (ih t) (f a)
  have hrep : ∀ (k : Nat) (v : Vec3 n) (f : Vec3 n → Nat),
      sumCoord f (List.replicate k v) = k * f v := by
    intro k v f; induction k with
    | zero => simp [sumCoord]
    | succ k ih => simp [List.replicate_succ, sumCoord, ih, Nat.succ_mul]; omega
  have hSx : sumCoord (fun v => v.x) S = n - 1 := by
    simp only [S, sumCoord_append, hrep, e1, e2, e3]; omega
  have hSy : sumCoord (fun v => v.y) S = n - 1 := by
    simp only [S, sumCoord_append, hrep, e1, e2, e3]; omega
  have hSz : sumCoord (fun v => v.z) S = n - 1 := by
    simp only [S, sumCoord_append, hrep, e1, e2, e3]; omega
  have hx_lt : sumCoord (fun v => v.x) (select bs S) < n := by have := hle_orig (fun v => v.x) bs S; omega
  have hy_lt : sumCoord (fun v => v.y) (select bs S) < n := by have := hle_orig (fun v => v.y) bs S; omega
  have hz_lt : sumCoord (fun v => v.z) (select bs S) < n := by have := hle_orig (fun v => v.z) bs S; omega
  rw [Nat.mod_eq_of_lt hx_lt] at hzx
  rw [Nat.mod_eq_of_lt hy_lt] at hzy
  rw [Nat.mod_eq_of_lt hz_lt] at hzz
  have hmem1 : ∀ v ∈ S, v.x + v.y + v.z = 1 := by
    intro v hv; simp only [S, List.mem_append, List.mem_replicate] at hv
    rcases hv with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> rfl
  have htot := hbound bs S hmem1
  omega

end DavenportC53

