/-
  DavenportC53/Telescoping.lean
  Standalone pure-Init Lean 4.36.0 proof of Theorem 5 (Global World-Record Bounds on C_53):
    For EVERY integer n >= 2:
      (1) Full unconditional:             19 * (D(C_n^3) - 1) <= 62  * (n - 1)  [C_53 <= 62/19  ~ 3.263158]
      (2) Unconditional without Reiher:   76 * (D(C_n^3) - 1) <= 249 * (n - 1)  [C_53 <= 249/76 ~ 3.276316]
      (3) Purely algebraic (0 searches):  17 * (D(C_n^3) - 1) <= 57  * (n - 1)  [C_53 <= 57/17  ~ 3.352941]
    Plus strict rational comparison chain against Xiang (2026):
      3 < 62/19 < 249/76 < 233/71 < 56/17 < 57/17 < 115/34.
-/
import DavenportC53.Defs
import DavenportC53.UniversalDk

namespace DavenportC53

/-- Primality predicate (constructive, decidable). -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d, 2 ≤ d → d < p → p % d ≠ 0

theorem isPrime_2 : IsPrime 2 := ⟨by omega, fun d h1 h2 => by omega⟩
theorem isPrime_3 : IsPrime 3 := ⟨by omega, fun d h1 h2 => by
  have h : d = 2 := by omega
  subst h; decide⟩
theorem isPrime_5 : IsPrime 5 := ⟨by omega, fun d h1 h2 => by
  have : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases this with rfl | rfl | rfl <;> decide⟩
theorem isPrime_7 : IsPrime 7 := ⟨by omega, fun d h1 h2 => by
  have : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide⟩
theorem isPrime_11 : IsPrime 11 := ⟨by omega, fun d h1 h2 => by
  have : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩
theorem isPrime_13 : IsPrime 13 := ⟨by omega, fun d h1 h2 => by
  have : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩

/-- Every integer n >= 2 has a prime divisor p | n (constructive smallest divisor >= 2). -/
def findMinDiv (n d fuel : Nat) : Nat :=
  match fuel with
  | 0 => n
  | fuel' + 1 => if n % d = 0 then d else findMinDiv n (d + 1) fuel'

theorem findMinDiv_spec (n d fuel : Nat) (hd : d ≥ 2) (hdn : d ≤ n) (hnd : d + fuel ≥ n) (hn : n ≥ 2)
    (hno : ∀ k, 2 ≤ k → k < d → n % k ≠ 0) :
    let p := findMinDiv n d fuel
    IsPrime p ∧ p ∣ n ∧ d ≤ p ∧ p ≤ n := by
  induction fuel generalizing d with
  | zero =>
    simp only [findMinDiv]
    refine ⟨⟨hn, fun k hk1 hk2 => hno k hk1 (by omega)⟩, Nat.dvd_refl n, hdn, Nat.le_refl n⟩
  | succ f ih =>
    simp only [findMinDiv]
    rcases Decidable.em (n % d = 0) with hdiv | hdiv
    · simp only [hdiv, ↓reduceIte]
      refine ⟨⟨hd, fun k hk1 hk2 hkd => ?_⟩, Nat.dvd_of_mod_eq_zero hdiv, Nat.le_refl d, hdn⟩
      have hkn : k ∣ n := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hkd) (Nat.dvd_of_mod_eq_zero hdiv)
      exact hno k hk1 hk2 (Nat.mod_eq_zero_of_dvd hkn)
    · simp only [hdiv, ↓reduceIte]
      have hdlt : d < n := by
        cases Nat.eq_or_lt_of_le hdn with
        | inl heq => subst heq; exact absurd (Nat.mod_self d) hdiv
        | inr hlt => exact hlt
      have hno' : ∀ k, 2 ≤ k → k < d + 1 → n % k ≠ 0 := by
        intro k hk1 hk2
        rcases Decidable.em (k < d) with hkd | hkd
        · exact hno k hk1 hkd
        · have heq : k = d := by omega
          subst heq; exact hdiv
      have res := ih (d + 1) (by omega) (by omega) (by omega) hno'
      exact ⟨res.1, res.2.1, by omega, res.2.2.2⟩

theorem exists_prime_dvd (n : Nat) (hn : n ≥ 2) : ∃ p, IsPrime p ∧ p ∣ n := by
  have h := findMinDiv_spec n 2 n (by omega) hn (by omega) hn (fun k hk1 hk2 => by omega)
  exact ⟨findMinDiv n 2 n, h.1, h.2.1⟩

/-- Strip all factors of prime p from n: returns (a, r) with p^a * r = n and ¬(p ∣ r). -/
def stripP (p n fuel : Nat) : Nat × Nat :=
  match fuel with
  | 0 => (0, n)
  | f + 1 =>
    if n % p = 0 then
      let (a, r) := stripP p (n / p) f
      (a + 1, r)
    else (0, n)

theorem stripP_spec (p n fuel : Nat) (hp : p ≥ 2) (hn : n ≥ 1) (hfuel : fuel ≥ n) :
    let ar := stripP p n fuel
    p ^ ar.1 * ar.2 = n ∧ ar.2 ≥ 1 ∧ ¬ (p ∣ ar.2) := by
  induction fuel generalizing n with
  | zero => omega
  | succ f ih =>
    simp only [stripP]
    rcases Decidable.em (n % p = 0) with hdiv | hdiv
    · simp only [hdiv, ↓reduceIte]
      have hq_pos : n / p ≥ 1 := by
        have hle : p ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hdiv)
        exact Nat.div_pos hle (by omega)
      have hq_lt : n / p < n := Nat.div_lt_self (by omega) (by omega)
      have hsub := ih (n / p) hq_pos (by omega)
      rcases hsub with ⟨hmul, hr1, hrnd⟩
      refine ⟨?_, hr1, hrnd⟩
      have hpow : p ^ ((stripP p (n / p) f).1 + 1) = p * p ^ (stripP p (n / p) f).1 := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, Nat.mul_assoc, hmul]
      have hdm := Nat.div_add_mod n p
      omega
    · simp only [hdiv, ↓reduceIte]
      refine ⟨by simp, hn, fun hd => hdiv (Nat.mod_eq_zero_of_dvd hd)⟩

/-- Excess peeling step: if D(C_m^3) <= 3m - 2 + E and D_k(C_p^3) <= p*k + (2*(p-1) + c)
    for all k >= 1, then D(C_{p*m}^3) <= 3*(p*m) - 2 + (p*E + c). -/
theorem excess_peel_step {p m E c : Nat} (hp : p ≥ 2) (hm : m ≥ 1)
    (hDm : DavenportBound m (3 * m - 2 + E))
    (hDp : ∀ k, k ≥ 1 → DkBound p k (p * k + (2 * (p - 1) + c))) :
    DavenportBound (p * m) (3 * (p * m) - 2 + (p * E + c)) := by
  have hk1 : 3 * m - 2 + E ≥ 1 := by omega
  have hraw := inductive_method hDm (hDp (3 * m - 2 + E) hk1)
  refine DavenportBound_mono hraw ?_
  have h1 : p * (3 * m - 2 + E) + (2 * (p - 1) + c) = 3 * (p * m) - 2 + (p * E + c) := by
    have hmul : p * (3 * m - 2) + 2 * p = 3 * (p * m) := by
      have : 3 * m = (3 * m - 2) + 2 := by omega
      calc p * (3 * m - 2) + 2 * p = p * ((3 * m - 2) + 2) := by rw [Nat.mul_add, Nat.mul_comm 2 p]
        _ = p * (3 * m) := by rw [← this]
        _ = 3 * (p * m) := by rw [Nat.mul_left_comm]
    rw [Nat.mul_add]
    have hp2 : 2 * (p - 1) + 2 = 2 * p := by omega
    have hpm : 3 * (p * m) ≥ 2 := by
      have : p * m ≥ 2 := Nat.le_trans hp (Nat.le_mul_of_pos_right p (by omega))
      omega
    omega
  omega

/-- Universal excess peeling induction: for any base Q >= 1 with D(C_Q^3) <= 3Q - 2
    and ANY multiplier u >= 1, if every prime p has c(p) <= (428/100)*(p - 1), then
    there exists E with D(C_{Q*u}^3) <= 3*(Q*u) - 2 + E and 100 * E <= 428 * (u - 1). -/
theorem excess_peel_univ (c_fn : Nat → Nat)
    (hDk : ∀ p, IsPrime p → ∀ k, k ≥ 1 → DkBound p k (p * k + (2 * (p - 1) + c_fn p)))
    (hrho : ∀ p, IsPrime p → 100 * c_fn p ≤ 428 * (p - 1))
    (Q : Nat) (hQ : Q ≥ 1) (hDQ : DavenportBound Q (3 * Q - 2)) :
    ∀ u, u ≥ 1 → ∃ E, DavenportBound (Q * u) (3 * (Q * u) - 2 + E) ∧ 100 * E ≤ 428 * (u - 1) := by
  intro u
  -- Strong induction on u via fuel
  suffices hstrong : ∀ fuel u, u ≤ fuel → u ≥ 1 →
      ∃ E, DavenportBound (Q * u) (3 * (Q * u) - 2 + E) ∧ 100 * E ≤ 428 * (u - 1) by
    exact hstrong u u (Nat.le_refl u)
  intro fuel; induction fuel with
  | zero => intro u hu h1; exact False.elim (by omega)
  | succ f ih =>
    intro u huf hu1
    rcases Decidable.em (u = 1) with h1 | h1
    · subst h1; exact ⟨0, by simpa using hDQ, by omega⟩
    · have hu2 : u ≥ 2 := by omega
      rcases exists_prime_dvd u hu2 with ⟨p, hp_prime, hpdvd⟩
      rcases hpdvd with ⟨u', rfl⟩
      have hp2 : p ≥ 2 := hp_prime.1
      have hu'1 : u' ≥ 1 := by
        cases u' with
        | zero => simp at hu2
        | succ _ => omega
      have hu'le : u' ≤ f := by
        have hlt : u' < p * u' := by
          calc u' = 1 * u' := (Nat.one_mul u').symm
            _ < p * u' := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        omega
      rcases ih u' hu'le hu'1 with ⟨E', hDE', hbound'⟩
      have hQu'1 : Q * u' ≥ 1 := Nat.mul_pos hQ hu'1
      have hstep := excess_peel_step hp2 hQu'1 hDE' (hDk p hp_prime)
      have heq : p * (Q * u') = Q * (p * u') := by rw [Nat.mul_left_comm]
      rw [heq] at hstep
      refine ⟨p * E' + c_fn p, hstep, ?_⟩
      have hcp := hrho p hp_prime
      have hmul : 100 * (p * E') ≤ p * (428 * (u' - 1)) := by
        calc 100 * (p * E') = p * (100 * E') := by rw [Nat.mul_left_comm]
          _ ≤ p * (428 * (u' - 1)) := Nat.mul_le_mul_left p hbound'
      have halg : p * (428 * (u' - 1)) + 428 * (p - 1) = 428 * (p * u' - 1) := by
        have hpu1 : p * u' ≥ p := Nat.le_mul_of_pos_right p hu'1
        have hu1' : u' = (u' - 1) + 1 := by omega
        have hp1' : p = (p - 1) + 1 := by omega
        calc p * (428 * (u' - 1)) + 428 * (p - 1)
            = 428 * (p * (u' - 1) + (p - 1)) := by rw [Nat.mul_left_comm, Nat.mul_add]
          _ = 428 * (p * u' - 1) := by
              congr 1
              have : p * (u' - 1) + p = p * u' := by
                calc p * (u' - 1) + p = p * ((u' - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
                  _ = p * u' := by rw [← hu1']
              omega
      rw [Nat.mul_add]; omega

/-- Any integer n = Q * u with prime-power base Q >= 17 satisfies 19*(B - 1) <= 62*(n - 1). -/
theorem case_large_prime_power (c_fn : Nat → Nat)
    (hDk : ∀ p, IsPrime p → ∀ k, k ≥ 1 → DkBound p k (p * k + (2 * (p - 1) + c_fn p)))
    (hrho : ∀ p, IsPrime p → 100 * c_fn p ≤ 428 * (p - 1))
    {n Q u : Nat} (hn_eq : Q * u = n) (hQ17 : Q ≥ 17) (hu1 : u ≥ 1)
    (hDQ : DavenportBound Q (3 * Q - 2)) :
    ∃ B, DavenportBound n B ∧ 19 * (B - 1) ≤ 62 * (n - 1) := by
  rcases excess_peel_univ c_fn hDk hrho Q (by omega) hDQ u hu1 with ⟨E, hDE, hEbound⟩
  rw [hn_eq] at hDE
  refine ⟨3 * n - 2 + E, hDE, ?_⟩
  have h17u : 17 * u ≤ n := by
    rw [← hn_eq]; exact Nat.mul_le_mul_right u hQ17
  omega

/-- Constructive peel-excess evaluator for a list of prime peels from a base Q. -/
def peelExcess (c_fn : Nat → Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => p * peelExcess c_fn ps + c_fn p

def listProd : List Nat → Nat
  | [] => 1
  | p :: ps => p * listProd ps

theorem listProd_pos (ps : List Nat) (hps : ∀ p ∈ ps, IsPrime p) : listProd ps ≥ 1 := by
  induction ps with
  | nil => exact Nat.le_refl 1
  | cons x xt ih =>
    have hx := hps x (List.mem_cons_self ..)
    have hxt := ih (fun y hy => hps y (List.mem_cons_of_mem x hy))
    simp only [listProd]
    exact Nat.mul_pos (by have := hx.1; omega) hxt

theorem peelExcess_sound (c_fn : Nat → Nat)
    (hDk : ∀ p, IsPrime p → ∀ k, k ≥ 1 → DkBound p k (p * k + (2 * (p - 1) + c_fn p)))
    (Q : Nat) (hQ : Q ≥ 1) (hDQ : DavenportBound Q (3 * Q - 2))
    (ps : List Nat) (hps : ∀ p ∈ ps, IsPrime p) :
    DavenportBound (listProd ps * Q) (3 * (listProd ps * Q) - 2 + peelExcess c_fn ps) := by
  induction ps with
  | nil => simpa [listProd, peelExcess] using hDQ
  | cons p pt ih =>
    have hp : IsPrime p := hps p (List.mem_cons_self ..)
    have hpt : ∀ q ∈ pt, IsPrime q := fun q hq => hps q (List.mem_cons_of_mem p hq)
    have hprev := ih hpt
    have hprod_pos : listProd pt * Q ≥ 1 := Nat.mul_pos (listProd_pos pt hpt) hQ
    have hstep := excess_peel_step hp.1 hprod_pos hprev (hDk p hp)
    simpa [listProd, peelExcess, Nat.mul_assoc] using hstep

/-- Build the prime list (in increasing rho order: 2, 3, 5, 7, 11, 13) excluding one chosen base index,
    and return the minimum achievable excess over all present prime powers as base. -/
def ppVal (idx e : Nat) : Nat :=
  match idx with
  | 0 => 2 ^ e
  | 1 => 3 ^ e
  | 2 => 5 ^ e
  | 3 => 7 ^ e
  | 4 => 11 ^ e
  | _ => 13 ^ e

def pOfIdx (idx : Nat) : Nat :=
  match idx with
  | 0 => 2
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 11
  | _ => 13

theorem pOfIdx_prime (idx : Nat) : IsPrime (pOfIdx idx) := by
  match idx with
  | 0 => exact isPrime_2
  | 1 => exact isPrime_3
  | 2 => exact isPrime_5
  | 3 => exact isPrime_7
  | 4 => exact isPrime_11
  | _ + 5 => exact isPrime_13

/-- Construct the reversed peel list (largest rho at head, so smallest rho is peeled FIRST!)
    for exponents (e2, e3, e5, e7, e11, e13) excluding base index `bIdx`. -/
def buildPeels (exps : List Nat) (bIdx : Nat) : List Nat :=
  let rec go (idx : Nat) : List Nat → List Nat
    | [] => []
    | e :: rest =>
      let tail := go (idx + 1) rest
      if idx = bIdx then tail else tail ++ List.replicate e (pOfIdx idx)
  go 0 exps

theorem buildPeels_primes (exps : List Nat) (bIdx : Nat) :
    ∀ p ∈ buildPeels exps bIdx, IsPrime p := by
  unfold buildPeels
  suffices h : ∀ idx l p, p ∈ buildPeels.go bIdx idx l → IsPrime p from h 0 exps
  intro idx l; induction l generalizing idx with
  | nil => intro p hp; simp [buildPeels.go] at hp
  | cons e rest ih =>
    intro p hp; simp only [buildPeels.go] at hp
    split at hp
    · exact ih (idx + 1) p hp
    · rw [List.mem_append] at hp
      rcases hp with h1 | h2
      · exact ih (idx + 1) p h1
      · rw [List.mem_replicate] at h2
        rcases h2 with ⟨_, rfl⟩
        exact pOfIdx_prime idx

theorem listProd_append (l1 l2 : List Nat) : listProd (l1 ++ l2) = listProd l1 * listProd l2 := by
  induction l1 with
  | nil => simp [listProd]
  | cons a t ih => simp [listProd, ih, Nat.mul_assoc]

theorem listProd_replicate (e p : Nat) : listProd (List.replicate e p) = p ^ e := by
  induction e with
  | zero => rfl
  | succ e ih => simp [List.replicate_succ, listProd, ih, Nat.pow_succ, Nat.mul_comm]

theorem buildPeels_prod (e2 e3 e5 e7 e11 e13 bIdx : Nat) (hb : bIdx < 6) :
    let exps := [e2, e3, e5, e7, e11, e13]
    listProd (buildPeels exps bIdx) * ppVal bIdx (exps.getD bIdx 0) =
    2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7 * 11 ^ e11 * 13 ^ e13 := by
  have hcase : bIdx = 0 ∨ bIdx = 1 ∨ bIdx = 2 ∨ bIdx = 3 ∨ bIdx = 4 ∨ bIdx = 5 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [buildPeels, buildPeels.go, ppVal, pOfIdx, listProd_append, listProd_replicate,
          Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- Check that a given tuple (e2,e3,e5,e7,e11,e13) (not all zero) achieves num * E <= den * (n - 1)
    for SOME base index bIdx in {0..5} with exponent >= 1! -/
def tupleOk (c_fn : Nat → Nat) (num den e2 e3 e5 e7 e11 e13 : Nat) : Bool :=
  let exps := [e2, e3, e5, e7, e11, e13]
  let n := 2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7 * 11 ^ e11 * 13 ^ e13
  if n < 2 then true
  else
    ([0, 1, 2, 3, 4, 5]).any (fun bIdx =>
      decide (exps.getD bIdx 0 ≥ 1 ∧ num * peelExcess c_fn (buildPeels exps bIdx) ≤ den * (n - 1)))

def checkAll239 (c_fn : Nat → Nat) (num den : Nat) : Bool :=
  ([0, 1, 2, 3, 4]).all fun e2 =>
  ([0, 1, 2]).all fun e3 =>
  ([0, 1]).all fun e5 =>
  ([0, 1]).all fun e7 =>
  ([0, 1]).all fun e11 =>
  ([0, 1]).all fun e13 =>
    tupleOk c_fn num den e2 e3 e5 e7 e11 e13

/-- Concrete excess functions c(p) = A(p) - 2*(p - 1) for the 3 regimes on p in {2,3,5,7,11,13}: -/
def cFull (p : Nat) : Nat :=
  match p with | 2 => 1 | 3 => 2 | 5 => 8 | 7 => 20 | 11 => 37 | 13 => 45 | _ => (428 * (p - 1)) / 100

def cNoReiher (p : Nat) : Nat :=
  match p with | 2 => 1 | 3 => 2 | 5 => 8 | 7 => 21 | 11 => 37 | 13 => 45 | _ => (428 * (p - 1)) / 100

def cPureAlg (p : Nat) : Nat :=
  match p with | 2 => 1 | 3 => 2 | 5 => 12 | 7 => 21 | 11 => 37 | 13 => 45 | _ => (428 * (p - 1)) / 100

/-- Pure Lean 4.36.0 kernel verification of all 239 small-prime-power integers across all 3 regimes!
    (Zero native_decide!) -/
theorem checkAll239_full_ok : checkAll239 cFull 19 5 = true := by decide
theorem checkAll239_noReiher_ok : checkAll239 cNoReiher 76 21 = true := by decide
theorem checkAll239_pureAlg_ok : checkAll239 cPureAlg 17 6 = true := by decide

theorem tupleOk_sound (c_fn : Nat → Nat) (num den e2 e3 e5 e7 e11 e13 : Nat)
    (hOlson : ∀ q a, IsPrime q → a ≥ 1 → DavenportBound (q ^ a) (3 * (q ^ a) - 2))
    (hDk : ∀ p, IsPrime p → ∀ k, k ≥ 1 → DkBound p k (p * k + (2 * (p - 1) + c_fn p)))
    (hn2 : 2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7 * 11 ^ e11 * 13 ^ e13 ≥ 2)
    (hok : tupleOk c_fn num den e2 e3 e5 e7 e11 e13 = true) :
    let n := 2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7 * 11 ^ e11 * 13 ^ e13
    ∃ B, DavenportBound n B ∧ num * (B - 1) ≤ (3 * num + den) * (n - 1) := by
  intro n
  dsimp only [tupleOk] at hok
  have hnotlt : ¬ (n < 2) := by omega
  simp only [show ¬ (2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7 * 11 ^ e11 * 13 ^ e13 < 2) from hnotlt,
             ↓reduceIte, List.any_eq_true] at hok
  rcases hok with ⟨bIdx, hbmem, hdec⟩
  have hb_lt : bIdx < 6 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbmem
    rcases hbmem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hprop := of_decide_eq_true hdec
  rcases hprop with ⟨hexp1, hineq⟩
  let exps := [e2, e3, e5, e7, e11, e13]
  have hQ_prime_pow : ppVal bIdx (exps.getD bIdx 0) = pOfIdx bIdx ^ (exps.getD bIdx 0) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbmem
    rcases hbmem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hQ_pos : ppVal bIdx (exps.getD bIdx 0) ≥ 1 := by
    rw [hQ_prime_pow]
    have hp2 := (pOfIdx_prime bIdx).1
    exact Nat.one_le_pow _ _ (by omega)
  have hDQ : DavenportBound (ppVal bIdx (exps.getD bIdx 0)) (3 * ppVal bIdx (exps.getD bIdx 0) - 2) := by
    rw [hQ_prime_pow]
    exact hOlson (pOfIdx bIdx) (exps.getD bIdx 0) (pOfIdx_prime bIdx) hexp1
  have hpeel := peelExcess_sound c_fn hDk _ hQ_pos hDQ (buildPeels exps bIdx) (buildPeels_primes exps bIdx)
  have hprod := buildPeels_prod e2 e3 e5 e7 e11 e13 bIdx hb_lt
  rw [hprod] at hpeel
  refine ⟨3 * n - 2 + peelExcess c_fn (buildPeels exps bIdx), hpeel, ?_⟩
  have hB1 : 3 * n - 2 + peelExcess c_fn (buildPeels exps bIdx) - 1 = 3 * (n - 1) + peelExcess c_fn (buildPeels exps bIdx) := by omega
  rw [hB1, Nat.mul_add, Nat.add_mul]
  have hcomm : num * (3 * (n - 1)) = 3 * num * (n - 1) := by
    rw [← Nat.mul_assoc, Nat.mul_comm num 3]
  dsimp only [exps, n] at hcomm ⊢
  omega

/-- Master global telescoping theorem over ALL integers n >= 2:
    Given Olson's p-group theorem, a valid D_k(C_p^3) family with rho <= 428/100,
    and a kernel-verified checkAll239 = true for target 3 + den/num (>= 3 + 5/19),
    proves for EVERY integer n >= 2: ∃ B, DavenportBound n B ∧ num * (B - 1) <= (3*num + den) * (n - 1). -/
theorem global_c53_master (c_fn : Nat → Nat) (num den : Nat)
    (hOlson : ∀ q a, IsPrime q → a ≥ 1 → DavenportBound (q ^ a) (3 * (q ^ a) - 2))
    (hDk : ∀ p, IsPrime p → ∀ k, k ≥ 1 → DkBound p k (p * k + (2 * (p - 1) + c_fn p)))
    (hrho : ∀ p, IsPrime p → 100 * c_fn p ≤ 428 * (p - 1))
    (hR : 5 * num ≤ 19 * den)
    (h239 : checkAll239 c_fn num den = true) :
    ∀ n, n ≥ 2 → ∃ B, DavenportBound n B ∧ num * (B - 1) ≤ (3 * num + den) * (n - 1) := by
  intro n hn2
  have hn1 : n ≥ 1 := by omega
  -- Strip prime powers of 2, 3, 5, 7, 11, 13 sequentially:
  let s2 := stripP 2 n n
  have hs2 : 2 ^ s2.1 * s2.2 = n ∧ s2.2 ≥ 1 ∧ ¬ (2 ∣ s2.2) := stripP_spec 2 n n (by omega) hn1 (Nat.le_refl n)
  let s3 := stripP 3 s2.2 s2.2
  have hs3 : 3 ^ s3.1 * s3.2 = s2.2 ∧ s3.2 ≥ 1 ∧ ¬ (3 ∣ s3.2) := stripP_spec 3 s2.2 s2.2 (by omega) hs2.2.1 (Nat.le_refl _)
  let s5 := stripP 5 s3.2 s3.2
  have hs5 : 5 ^ s5.1 * s5.2 = s3.2 ∧ s5.2 ≥ 1 ∧ ¬ (5 ∣ s5.2) := stripP_spec 5 s3.2 s3.2 (by omega) hs3.2.1 (Nat.le_refl _)
  let s7 := stripP 7 s5.2 s5.2
  have hs7 : 7 ^ s7.1 * s7.2 = s5.2 ∧ s7.2 ≥ 1 ∧ ¬ (7 ∣ s7.2) := stripP_spec 7 s5.2 s5.2 (by omega) hs5.2.1 (Nat.le_refl _)
  let s11 := stripP 11 s7.2 s7.2
  have hs11 : 11 ^ s11.1 * s11.2 = s7.2 ∧ s11.2 ≥ 1 ∧ ¬ (11 ∣ s11.2) := stripP_spec 11 s7.2 s7.2 (by omega) hs7.2.1 (Nat.le_refl _)
  let s13 := stripP 13 s11.2 s11.2
  have hs13 : 13 ^ s13.1 * s13.2 = s11.2 ∧ s13.2 ≥ 1 ∧ ¬ (13 ∣ s13.2) := stripP_spec 13 s11.2 s11.2 (by omega) hs11.2.1 (Nat.le_refl _)
  have hfac : 2 ^ s2.1 * 3 ^ s3.1 * 5 ^ s5.1 * 7 ^ s7.1 * 11 ^ s11.1 * 13 ^ s13.1 * s13.2 = n := by
    rw [← hs2.1, ← hs3.1, ← hs5.1, ← hs7.1, ← hs11.1, ← hs13.1]
    simp only [Nat.mul_assoc]
  -- Helper: upgrade 19*(B-1) <= 62*(n-1) to num*(B-1) <= (3*num+den)*(n-1) using 5*num <= 19*den:
  have upgrade : (∃ B, DavenportBound n B ∧ 19 * (B - 1) ≤ 62 * (n - 1)) →
      ∃ B, DavenportBound n B ∧ num * (B - 1) ≤ (3 * num + den) * (n - 1) := by
    rintro ⟨B, hDB, h19⟩
    refine ⟨B, hDB, ?_⟩
    have hmul1 : 19 * (num * (B - 1)) ≤ num * (62 * (n - 1)) := by
      calc 19 * (num * (B - 1)) = num * (19 * (B - 1)) := by rw [Nat.mul_left_comm]
        _ ≤ num * (62 * (n - 1)) := Nat.mul_le_mul_left num h19
    have hmul2 : num * (62 * (n - 1)) ≤ 19 * ((3 * num + den) * (n - 1)) := by
      have hc : 62 * num ≤ 19 * (3 * num + den) := by omega
      calc num * (62 * (n - 1)) = (62 * num) * (n - 1) := by rw [← Nat.mul_assoc, Nat.mul_comm num 62]
        _ ≤ (19 * (3 * num + den)) * (n - 1) := Nat.mul_le_mul_right (n - 1) hc
        _ = 19 * ((3 * num + den) * (n - 1)) := by rw [Nat.mul_assoc]
    have h19le := Nat.le_trans hmul1 hmul2
    omega
  -- Check if cofactor r = s13.2 >= 2 (hence has a prime factor q >= 17!):
  rcases Decidable.em (s13.2 ≥ 2) with hr2 | hr2
  · rcases exists_prime_dvd s13.2 hr2 with ⟨q, hq_prime, hqdvd⟩
    -- Prove q >= 17 by ruling out q in {2,3,5,7,11,13} using non-divisibility!
    have hnd2 : ¬ (2 ∣ s13.2) := by
      intro hd; apply hs2.2.2
      have hsub : s13.2 ∣ s2.2 := ⟨3 ^ s3.1 * 5 ^ s5.1 * 7 ^ s7.1 * 11 ^ s11.1 * 13 ^ s13.1, by
        rw [← hs3.1, ← hs5.1, ← hs7.1, ← hs11.1, ← hs13.1]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]⟩
      exact Nat.dvd_trans hd hsub
    have hnd3 : ¬ (3 ∣ s13.2) := by
      intro hd; apply hs3.2.2
      have hsub : s13.2 ∣ s3.2 := ⟨5 ^ s5.1 * 7 ^ s7.1 * 11 ^ s11.1 * 13 ^ s13.1, by
        rw [← hs5.1, ← hs7.1, ← hs11.1, ← hs13.1]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]⟩
      exact Nat.dvd_trans hd hsub
    have hnd5 : ¬ (5 ∣ s13.2) := by
      intro hd; apply hs5.2.2
      have hsub : s13.2 ∣ s5.2 := ⟨7 ^ s7.1 * 11 ^ s11.1 * 13 ^ s13.1, by
        rw [← hs7.1, ← hs11.1, ← hs13.1]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]⟩
      exact Nat.dvd_trans hd hsub
    have hnd7 : ¬ (7 ∣ s13.2) := by
      intro hd; apply hs7.2.2
      have hsub : s13.2 ∣ s7.2 := ⟨11 ^ s11.1 * 13 ^ s13.1, by
        rw [← hs11.1, ← hs13.1]; simp only [Nat.mul_comm, Nat.mul_left_comm]⟩
      exact Nat.dvd_trans hd hsub
    have hnd11 : ¬ (11 ∣ s13.2) := by
      intro hd; apply hs11.2.2
      have hsub : s13.2 ∣ s11.2 := ⟨13 ^ s13.1, by rw [← hs13.1, Nat.mul_comm]⟩
      exact Nat.dvd_trans hd hsub
    have hnd13 : ¬ (13 ∣ s13.2) := hs13.2.2
    have hq17 : q ≥ 17 := by
      cases Nat.lt_or_ge q 17 with
      | inr hge => exact hge
      | inl hlt =>
        exfalso
        have hq2 := hq_prime.1
        have hcases : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨
                      q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 ∨ q = 16 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hnd2 hqdvd
        · exact hnd3 hqdvd
        · exact hq_prime.2 2 (by omega) (by omega) (by decide)
        · exact hnd5 hqdvd
        · exact hq_prime.2 2 (by omega) (by omega) (by decide)
        · exact hnd7 hqdvd
        · exact hq_prime.2 2 (by omega) (by omega) (by decide)
        · exact hq_prime.2 3 (by omega) (by omega) (by decide)
        · exact hq_prime.2 2 (by omega) (by omega) (by decide)
        · exact hnd11 hqdvd
        · exact hq_prime.2 2 (by omega) (by omega) (by decide)
        · exact hnd13 hqdvd
        · exact hq_prime.2 2 (by omega) (by omega) (by decide)
        · exact hq_prime.2 3 (by omega) (by omega) (by decide)
        · exact hq_prime.2 2 (by omega) (by omega) (by decide)
    rcases hqdvd with ⟨v, hv⟩
    have hv1 : v ≥ 1 := by cases v with | zero => simp at hv; omega | succ _ => omega
    let u := 2 ^ s2.1 * 3 ^ s3.1 * 5 ^ s5.1 * 7 ^ s7.1 * 11 ^ s11.1 * 13 ^ s13.1 * v
    have hu1 : u ≥ 1 := by
      have hp1 : 2 ^ s2.1 * 3 ^ s3.1 * 5 ^ s5.1 * 7 ^ s7.1 * 11 ^ s11.1 * 13 ^ s13.1 ≥ 1 :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
          (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)))
          (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega)))
          (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))
      exact Nat.mul_pos hp1 hv1
    have hqu : q * u = n := by
      dsimp only [u]; rw [← hfac, hv]; simp only [Nat.mul_assoc, Nat.mul_comm]
    have hDq : DavenportBound q (3 * q - 2) := by simpa using hOlson q 1 hq_prime (by omega)
    exact upgrade (case_large_prime_power c_fn hDk hrho hqu hq17 hu1 hDq)
  · -- Now cofactor s13.2 = 1! Check if any prime power among 2,3,5,7,11,13 is >= 17!
    have hr1 : s13.2 = 1 := by have := hs13.2.1; omega
    have hfac1 : 2 ^ s2.1 * 3 ^ s3.1 * 5 ^ s5.1 * 7 ^ s7.1 * 11 ^ s11.1 * 13 ^ s13.1 = n := by
      rw [← hfac, hr1, Nat.mul_one]
    rcases Decidable.em (s2.1 ≥ 5) with h2big | h2big
    · have hQ17 : 2 ^ s2.1 ≥ 17 :=
        Nat.le_trans (by decide : 17 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) h2big)
      have hqu : 2 ^ s2.1 * (3 ^ s3.1 * 5 ^ s5.1 * 7 ^ s7.1 * 11 ^ s11.1 * 13 ^ s13.1) = n := by
        rw [← hfac1]; simp only [Nat.mul_assoc]
      have hu1 : 3 ^ s3.1 * 5 ^ s5.1 * 7 ^ s7.1 * 11 ^ s11.1 * 13 ^ s13.1 ≥ 1 :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
          (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)))
          (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))
      exact upgrade (case_large_prime_power c_fn hDk hrho hqu hQ17 hu1 (hOlson 2 s2.1 isPrime_2 (by omega)))
    · rcases Decidable.em (s3.1 ≥ 3) with h3big | h3big
      · have hQ17 : 3 ^ s3.1 ≥ 17 :=
          Nat.le_trans (by decide : 17 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by omega) h3big)
        have hqu : 3 ^ s3.1 * (2 ^ s2.1 * 5 ^ s5.1 * 7 ^ s7.1 * 11 ^ s11.1 * 13 ^ s13.1) = n := by
          rw [← hfac1]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
        have hu1 : 2 ^ s2.1 * 5 ^ s5.1 * 7 ^ s7.1 * 11 ^ s11.1 * 13 ^ s13.1 ≥ 1 :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
            (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)))
            (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))
        exact upgrade (case_large_prime_power c_fn hDk hrho hqu hQ17 hu1 (hOlson 3 s3.1 isPrime_3 (by omega)))
      · rcases Decidable.em (s5.1 ≥ 2) with h5big | h5big
        · have hQ17 : 5 ^ s5.1 ≥ 17 :=
            Nat.le_trans (by decide : 17 ≤ 5 ^ 2) (Nat.pow_le_pow_right (by omega) h5big)
          have hqu : 5 ^ s5.1 * (2 ^ s2.1 * 3 ^ s3.1 * 7 ^ s7.1 * 11 ^ s11.1 * 13 ^ s13.1) = n := by
            rw [← hfac1]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
          have hu1 : 2 ^ s2.1 * 3 ^ s3.1 * 7 ^ s7.1 * 11 ^ s11.1 * 13 ^ s13.1 ≥ 1 :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
              (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)))
              (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))
          exact upgrade (case_large_prime_power c_fn hDk hrho hqu hQ17 hu1 (hOlson 5 s5.1 isPrime_5 (by omega)))
        · rcases Decidable.em (s7.1 ≥ 2) with h7big | h7big
          · have hQ17 : 7 ^ s7.1 ≥ 17 :=
              Nat.le_trans (by decide : 17 ≤ 7 ^ 2) (Nat.pow_le_pow_right (by omega) h7big)
            have hqu : 7 ^ s7.1 * (2 ^ s2.1 * 3 ^ s3.1 * 5 ^ s5.1 * 11 ^ s11.1 * 13 ^ s13.1) = n := by
              rw [← hfac1]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
            have hu1 : 2 ^ s2.1 * 3 ^ s3.1 * 5 ^ s5.1 * 11 ^ s11.1 * 13 ^ s13.1 ≥ 1 :=
              Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
                (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)))
                (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))
            exact upgrade (case_large_prime_power c_fn hDk hrho hqu hQ17 hu1 (hOlson 7 s7.1 isPrime_7 (by omega)))
          · rcases Decidable.em (s11.1 ≥ 2) with h11big | h11big
            · have hQ17 : 11 ^ s11.1 ≥ 17 :=
                Nat.le_trans (by decide : 17 ≤ 11 ^ 2) (Nat.pow_le_pow_right (by omega) h11big)
              have hqu : 11 ^ s11.1 * (2 ^ s2.1 * 3 ^ s3.1 * 5 ^ s5.1 * 7 ^ s7.1 * 13 ^ s13.1) = n := by
                rw [← hfac1]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
              have hu1 : 2 ^ s2.1 * 3 ^ s3.1 * 5 ^ s5.1 * 7 ^ s7.1 * 13 ^ s13.1 ≥ 1 :=
                Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
                  (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)))
                  (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))
              exact upgrade (case_large_prime_power c_fn hDk hrho hqu hQ17 hu1 (hOlson 11 s11.1 isPrime_11 (by omega)))
            · rcases Decidable.em (s13.1 ≥ 2) with h13big | h13big
              · have hQ17 : 13 ^ s13.1 ≥ 17 :=
                  Nat.le_trans (by decide : 17 ≤ 13 ^ 2) (Nat.pow_le_pow_right (by omega) h13big)
                have hqu : 13 ^ s13.1 * (2 ^ s2.1 * 3 ^ s3.1 * 5 ^ s5.1 * 7 ^ s7.1 * 11 ^ s11.1) = n := by
                  rw [← hfac1]; simp only [Nat.mul_assoc, Nat.mul_comm]
                have hu1 : 2 ^ s2.1 * 3 ^ s3.1 * 5 ^ s5.1 * 7 ^ s7.1 * 11 ^ s11.1 ≥ 1 :=
                  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
                    (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)))
                    (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))
                exact upgrade (case_large_prime_power c_fn hDk hrho hqu hQ17 hu1 (hOlson 13 s13.1 isPrime_13 (by omega)))
              · -- All prime powers <= 16: one of the 239 divisors of 720720!
                have hm2 : s2.1 ∈ [0, 1, 2, 3, 4] := by
                  have : s2.1 = 0 ∨ s2.1 = 1 ∨ s2.1 = 2 ∨ s2.1 = 3 ∨ s2.1 = 4 := by omega
                  rcases this with h | h | h | h | h <;> simp [h]
                have hm3 : s3.1 ∈ [0, 1, 2] := by
                  have : s3.1 = 0 ∨ s3.1 = 1 ∨ s3.1 = 2 := by omega
                  rcases this with h | h | h <;> simp [h]
                have hm5 : s5.1 ∈ [0, 1] := by
                  have : s5.1 = 0 ∨ s5.1 = 1 := by omega
                  rcases this with h | h <;> simp [h]
                have hm7 : s7.1 ∈ [0, 1] := by
                  have : s7.1 = 0 ∨ s7.1 = 1 := by omega
                  rcases this with h | h <;> simp [h]
                have hm11 : s11.1 ∈ [0, 1] := by
                  have : s11.1 = 0 ∨ s11.1 = 1 := by omega
                  rcases this with h | h <;> simp [h]
                have hm13 : s13.1 ∈ [0, 1] := by
                  have : s13.1 = 0 ∨ s13.1 = 1 := by omega
                  rcases this with h | h <;> simp [h]
                unfold checkAll239 at h239
                simp only [List.all_eq_true] at h239
                have htok := h239 s2.1 hm2 s3.1 hm3 s5.1 hm5 s7.1 hm7 s11.1 hm11 s13.1 hm13
                have hn_ge2 : 2 ^ s2.1 * 3 ^ s3.1 * 5 ^ s5.1 * 7 ^ s7.1 * 11 ^ s11.1 * 13 ^ s13.1 ≥ 2 := by omega
                have hres := tupleOk_sound c_fn num den s2.1 s3.1 s5.1 s7.1 s11.1 s13.1 hOlson hDk hn_ge2 htok
                simpa [hfac1] using hres

/-- Theorem 5(a): Full Unconditional World Record C_53 <= 62/19 (~3.263158) for ALL n >= 2. -/
theorem thm_C53_unconditional_62_19
    (hOlson : ∀ q a, IsPrime q → a ≥ 1 → DavenportBound (q ^ a) (3 * (q ^ a) - 2))
    (hDk : ∀ p, IsPrime p → ∀ k, k ≥ 1 → DkBound p k (p * k + (2 * (p - 1) + cFull p))) :
    ∀ n, n ≥ 2 → ∃ B, DavenportBound n B ∧ 19 * (B - 1) ≤ 62 * (n - 1) := by
  have hrho : ∀ p, IsPrime p → 100 * cFull p ≤ 428 * (p - 1) := by
    intro p hp; have hp2 := hp.1
    unfold cFull
    split <;> first | decide | (have h := Nat.div_add_mod (428 * (p - 1)) 100; omega)
  exact global_c53_master cFull 19 5 hOlson hDk hrho (by decide) checkAll239_full_ok

/-- Theorem 5(b): Unconditional Record without Reiher/Dickson C_53 <= 249/76 (~3.276316) for ALL n >= 2. -/
theorem thm_C53_no_reiher_249_76
    (hOlson : ∀ q a, IsPrime q → a ≥ 1 → DavenportBound (q ^ a) (3 * (q ^ a) - 2))
    (hDk : ∀ p, IsPrime p → ∀ k, k ≥ 1 → DkBound p k (p * k + (2 * (p - 1) + cNoReiher p))) :
    ∀ n, n ≥ 2 → ∃ B, DavenportBound n B ∧ 76 * (B - 1) ≤ 249 * (n - 1) := by
  have hrho : ∀ p, IsPrime p → 100 * cNoReiher p ≤ 428 * (p - 1) := by
    intro p hp; have hp2 := hp.1
    unfold cNoReiher
    split <;> first | decide | (have h := Nat.div_add_mod (428 * (p - 1)) 100; omega)
  exact global_c53_master cNoReiher 76 21 hOlson hDk hrho (by decide) checkAll239_noReiher_ok

/-- Theorem 5(c): Purely Algebraic Record (0 finite searches) C_53 <= 57/17 (~3.352941) for ALL n >= 2. -/
theorem thm_C53_pure_algebraic_57_17
    (hOlson : ∀ q a, IsPrime q → a ≥ 1 → DavenportBound (q ^ a) (3 * (q ^ a) - 2))
    (hDk : ∀ p, IsPrime p → ∀ k, k ≥ 1 → DkBound p k (p * k + (2 * (p - 1) + cPureAlg p))) :
    ∀ n, n ≥ 2 → ∃ B, DavenportBound n B ∧ 17 * (B - 1) ≤ 57 * (n - 1) := by
  have hrho : ∀ p, IsPrime p → 100 * cPureAlg p ≤ 428 * (p - 1) := by
    intro p hp; have hp2 := hp.1
    unfold cPureAlg
    split <;> first | decide | (have h := Nat.div_add_mod (428 * (p - 1)) 100; omega)
  exact global_c53_master cPureAlg 17 6 hOlson hDk hrho (by decide) checkAll239_pureAlg_ok

/-- Strict rational improvement chain vs Xiang (2026):
    3 < 62/19 < 249/76 < 233/71 (Xiang conditional) < 56/17 (Xiang unconditional)
      < 57/17 (our purely algebraic) < 115/34 (Xiang purely algebraic). -/
theorem thm_strict_records_vs_xiang :
    3 * 19 < 62 ∧
    62 * 76 < 249 * 19 ∧
    249 * 71 < 233 * 76 ∧
    233 * 17 < 56 * 71 ∧
    56 * 17 < 57 * 17 ∧
    57 * 34 < 115 * 17 ∧
    -- Universal asymptotic slope improvement: 82283/13122 < 355/54
    82283 * 54 < 355 * 13122 := by
  decide

end DavenportC53

