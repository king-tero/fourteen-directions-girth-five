import Affine.Saturation
import Affine.Pollard
import Affine.Symmetric
import Affine.Loss
import Affine.Small
import Affine.Tail

/-! Sharp bound for the number of eligible pairs on one direction. -/

namespace GirFive

open Finset
open scoped Pointwise

theorem StrictWithin.mono {p Q d E F : ℕ} (hf : StrictWithin p Q d F) (he : E ≤ F) :
    StrictWithin p Q d E := by
  unfold StrictWithin at *
  exact lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ he) _) 2)) hf

private theorem fixed_case (E : ℕ) (he : E ≤ cap 13 9 0) :
    StrictWithin 13 (13 ^ 2) 9 E ∨ E = 30 := by
  rw [show cap 13 9 0 = 30 by decide] at he
  rcases lt_or_eq_of_le he with h | h
  · exact .inl (StrictWithin.mono (F := 29) (by unfold StrictWithin; decide) (by omega))
  · exact .inr h

variable {p : ℕ} [Fact p.Prime] {A B D : Finset (ZMod p)}

private theorem capped (hp : 3 ≤ p) (hf : Full A B D) :
    ∃ j : ℕ, 2*j ≤ p-1-#D ∧ p/2-j ≤ #D ∧ joint A B D ≤ cap p (#D) j ∧
    #D ≤ p-1 ∧ joint A B D + (2*(p/2-j)-#D)^2/4 ≤ (p/2-j)^2 := by
  obtain ⟨l, j, hl, hj, hd, hld⟩ := hf.parameters hp
  have ht : p/2-j = l := by omega
  have ha : #A * #B ≤ l^2 := by
    nlinarith [congrArg (fun n : ℕ => n^2) hl, sq_nonneg ((#A : ℤ) - #B)]
  have h₁ := (sum_cap (pollard p) hf l hl).trans ha
  have h₂ := (symmetric_cap hp (pollard p) hf l j hl hj).trans ha
  refine ⟨j, by omega, by omega, ?_, by omega, by rwa [ht]⟩
  unfold cap
  rw [ht]
  dsimp only
  split
  · rename_i hx
    exact le_min (by omega) (skew_cap hp hf l hl hx)
  · omega

/-- Maximization on any one direction, including the equality conditions.
The parameter E can omit any subset of eligible pairs. -/
theorem optimal (hp : 3 ≤ p) (r : ℕ) (hr : 2 ≤ r)
    (hz : 0 ∉ D) (ha : A ⊆ D) (hb : B ⊆ D) (hab : Disjoint A (-B))
    (E : ℕ) (he : E ≤ joint A B D) :
    Within p (p ^ r) (#D) E ∧
    (¬StrictWithin p (p ^ r) (#D) E → p = 13 ∧ r = 2 ∧ #D = 9 ∧ E = 30) := by
  obtain ⟨X, Y, hf, hu⟩ := saturate hz ha hb hab
  obtain ⟨j, hj, hl, hc, hd, ht⟩ := capped hp hf
  have hu' := he.trans hu
  by_cases hq : p^r < 80*p
  · rcases small_bound p r (#D) j Fact.out hp hr hq hd hj hl with h | ⟨hp', hr', hd', hj'⟩
    · have e := h.mono (hu'.trans hc)
      exact ⟨e.le, fun hn => (hn e).elim⟩
    · have he' := hu'.trans hc
      rw [hd', hp', hj'] at he'
      rw [hd', hp', hr']
      rcases fixed_case E he' with h | h
      · exact ⟨h.le, fun hn => (hn h).elim⟩
      · rw [h]
        exact ⟨by unfold Within; decide, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  · have e := tail_bound p (p^r) (#D) (p/2-j) E hp (by omega) hd
      (by have := (Fact.out : p.Prime).odd_of_ne_two (by omega)
          obtain ⟨n, hn⟩ := this
          omega) (by omega)
    exact ⟨e.le, fun hn => (hn e).elim⟩

end GirFive
