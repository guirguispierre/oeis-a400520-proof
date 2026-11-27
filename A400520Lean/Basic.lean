import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

namespace A400520

/-- The companion Pell recurrence `(u,v) ↦ (3u+8v,u+3v)`, starting at `(1,0)`. -/
def pellState : Nat → Nat × Nat
  | 0 => (1, 0)
  | k + 1 =>
      let s := pellState k
      (3 * s.1 + 8 * s.2, s.1 + 3 * s.2)

def pellU (k : Nat) : Nat := (pellState k).1
def pellV (k : Nat) : Nat := (pellState k).2

/-- The same recurrence as a permutation of pairs in `ZMod n`. -/
def stepEquiv (n : Nat) : Equiv.Perm (ZMod n × ZMod n) where
  toFun x := (3 * x.1 + 8 * x.2, x.1 + 3 * x.2)
  invFun x := (3 * x.1 - 8 * x.2, -x.1 + 3 * x.2)
  left_inv x := by
    ext <;> simp <;> ring
  right_inv x := by
    ext <;> simp <;> ring

lemma exists_positive_period (n : Nat) (hn : n ≠ 0) :
    ∃ t : Nat, 0 < t ∧ stepEquiv n ^ t = 1 := by
  letI : NeZero n := ⟨hn⟩
  exact ⟨orderOf (stepEquiv n), orderOf_pos _, pow_orderOf_eq_one _⟩

lemma perm_pow_apply (n : Nat) (t : Nat) (x : ZMod n × ZMod n) :
    (stepEquiv n ^ t) x = (fun y : ZMod n × ZMod n =>
      (3 * y.1 + 8 * y.2, y.1 + 3 * y.2))^[t] x := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']
      rfl

def modState (n : Nat) : Nat → ZMod n × ZMod n
  | 0 => (1, 0)
  | k + 1 =>
      let s := modState n k
      (3 * s.1 + 8 * s.2, s.1 + 3 * s.2)

lemma modState_eq_iterate (n : Nat) (t : Nat) :
    modState n t = (fun y : ZMod n × ZMod n =>
      (3 * y.1 + 8 * y.2, y.1 + 3 * y.2))^[t] (1, 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [Function.iterate_succ_apply']
      rw [← ih]
      rfl

lemma cast_pellState (n : Nat) (k : Nat) :
    ((pellU k : ZMod n), (pellV k : ZMod n)) = modState n k := by
  induction k with
  | zero => simp [pellU, pellV, pellState, modState]
  | succ k ih =>
      simp [pellU, pellV, pellState, modState]
      rw [← ih]
      simp [pellU, pellV]

lemma exists_mod_period_vanishes (n : Nat) (hn : n ≠ 0) :
    ∃ t : Nat, 0 < t ∧ ((pellV t : ZMod n) = 0) := by
  rcases exists_positive_period n hn with ⟨t, htpos, ht⟩
  use t, htpos
  have happ := congr_arg (fun e : Equiv.Perm (ZMod n × ZMod n) => e (1, 0)) ht
  simp at happ
  rw [perm_pow_apply, ← modState_eq_iterate] at happ
  have hsnd := congr_arg Prod.snd happ
  simp at hsnd
  have hp := congr_arg Prod.snd (cast_pellState n t)
  simp at hp
  exact hp.trans hsnd

lemma pell_invariant : ∀ k : Nat,
    pellU k ^ 2 = 8 * pellV k ^ 2 + 1 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      simp [pellU, pellV, pellState] at ih ⊢
      nlinarith

lemma exists_u_rep : ∀ k : Nat, ∃ x : Nat, pellU k = 2 * x + 1 := by
  intro k
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
      rcases ih with ⟨x, hx⟩
      use 3 * x + 4 * pellV k + 1
      change 3 * pellU k + 8 * pellV k =
        2 * (3 * x + 4 * pellV k + 1) + 1
      rw [hx]
      ring

lemma pellV_pos_of_succ (k : Nat) : 0 < pellV (k + 1) := by
  have hu : 0 < pellU k := by
    induction k with
    | zero => simp [pellU, pellState]
    | succ q ih =>
        change 0 < 3 * pellU q + 8 * pellV q
        omega
  change 0 < pellU k + 3 * pellV k
  omega

lemma pellU_pos (k : Nat) : 0 < pellU k := by
  induction k with
  | zero => simp [pellU, pellState]
  | succ k ih =>
      change 0 < 3 * pellU k + 8 * pellV k
      omega

lemma triangular_witness (k : Nat) :
    ∃ x : Nat, x * (x + 1) = 2 * pellV k ^ 2 := by
  rcases exists_u_rep k with ⟨x, hx⟩
  use x
  have hinv := pell_invariant k
  rw [hx] at hinv
  nlinarith

theorem zmod_natCast_eq_zero_iff_dvd' (n a : Nat) :
    (a : ZMod n) = 0 ↔ n ∣ a := by
  exact ZMod.natCast_eq_zero_iff a n

/-- Constructive strengthening of the A400520 conjecture.  For every positive
`n`, some positive multiple `n*k` is simultaneously a square and a triangular
number.  Here triangularity is encoded equivalently as `2*m = r*(r+1)`. -/
theorem every_positive_nat_divides_square_triangular (n : Nat) (hn : n ≠ 0) :
    ∃ k m s r : Nat, 0 < k ∧ m = n * k ∧ m = s ^ 2 ∧ 2 * m = r * (r + 1) := by
  rcases exists_mod_period_vanishes n hn with ⟨t, htpos, hzero⟩
  have hdvdv : n ∣ pellV t := by
    rwa [← zmod_natCast_eq_zero_iff_dvd' n (pellV t)]
  have hdvdvv : n ∣ pellV t ^ 2 := dvd_trans hdvdv (dvd_pow_self _ (by decide : 2 ≠ 0))
  let k := pellV t ^ 2 / n
  have hnk : n * k = pellV t ^ 2 := Nat.mul_div_cancel' hdvdvv
  have hvpos : 0 < pellV t := by
    cases t with
    | zero => cases htpos
    | succ q => exact pellV_pos_of_succ q
  have hmpos : 0 < pellV t ^ 2 := pow_pos hvpos 2
  have hkpos : 0 < k := by
    rw [← hnk] at hmpos
    apply Nat.pos_of_ne_zero
    intro hk0
    rw [hk0] at hmpos
    simp at hmpos
  rcases triangular_witness t with ⟨r, hr⟩
  refine ⟨k, pellV t ^ 2, pellV t, r, hkpos, ?_, rfl, ?_⟩
  · rw [hnk]
  · rw [hr]


lemma triangular_of_pronic {m r : Nat} (h : 2 * m = r * (r + 1)) :
    m = r * (r + 1) / 2 := by
  rw [← h, mul_comm 2 m]
  exact (Nat.mul_div_left m (by decide : 0 < 2)).symm

/-- The exact positive-multiplier form of the OEIS A400520 conjecture:
there is a positive multiplier `k` for which `n*k` itself is both square
and triangular. -/
theorem oeis_A400520_conjecture (n : Nat) (hn : n ≠ 0) :
    ∃ k : Nat, 0 < k ∧
      (∃ s : Nat, n * k = s ^ 2) ∧
      (∃ r : Nat, 2 * (n * k) = r * (r + 1)) := by
  rcases every_positive_nat_divides_square_triangular n hn with
    ⟨k, m, s, r, hk, hmnk, hms, hmr⟩
  refine ⟨k, hk, ⟨s, ?_⟩, ⟨r, ?_⟩⟩
  · rw [← hms, ← hmnk]
  · rw [← hmr, ← hmnk]

/-- The A400520 conjecture for every natural index, using the standard
triangular-number expression `r*(r+1)/2`. -/
theorem oeis_A400520_conjecture_all (n : Nat) :
    ∃ k : Nat, 0 < k ∧
      (∃ s : Nat, n * k = s ^ 2) ∧
      (∃ r : Nat, n * k = r * (r + 1) / 2) := by
  by_cases hn : n = 0
  · subst n
    exact ⟨1, by decide, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
  · rcases oeis_A400520_conjecture n hn with ⟨k, hk, hs, hr⟩
    rcases hs with ⟨s, hsq⟩
    rcases hr with ⟨r, hpr⟩
    exact ⟨k, hk, ⟨s, hsq⟩, ⟨r, triangular_of_pronic hpr⟩⟩

#print axioms oeis_A400520_conjecture_all

end A400520
