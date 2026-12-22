import Affine.Optimal

namespace GirFive

open Finset
open scoped Pointwise

/-- The squared edge ratio for any collection of projective directions,
with the common factors cancelled. -/
theorem all_directions {p r : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hr : 2 ≤ r)
    {ι : Type} [Fintype ι] [Nonempty ι] (hi : Fintype.card ι * (p - 1) = p^r - 1)
    (D : Finset (ZMod p)) (hz : 0 ∉ D)
    (A B : ι → Finset (ZMod p)) (E : ι → ℕ)
    (ha : ∀ i, A i ⊆ D) (hb : ∀ i, B i ⊆ D)
    (hab : ∀ i, Disjoint (A i) (-(B i)))
    (he : ∀ i, E i ≤ joint (A i) (B i) D) :
    let Q := p^r
    let left := 6018307841 * 8 * (Q * (Q - #D) + ∑ i, E i)^2
    let right := 6032412800 * Q * (2*Q - #D)^3
    left ≤ right ∧ (left = right → p = 13 ∧ r = 2 ∧ #D = 9) := by
  intro Q left right
  obtain ⟨i, _, hmax⟩ := exists_max_image univ E univ_nonempty
  obtain ⟨hu, hrigid⟩ := optimal hp r hr hz (ha i) (hb i) (hab i) (E i) (he i)
  have hsum : (∑ j, E j) ≤ Fintype.card ι * E i := by
    simpa using sum_le_card_nsmul univ E (E i) hmax
  have hs : (p-1) * (Q * (Q - #D) + ∑ j, E j) ≤
      (p-1)*Q*(Q - #D) + (Q-1)*E i := by
    calc
      _ ≤ (p-1) * (Q * (Q - #D) + Fintype.card ι * E i) := by gcongr
      _ = (p-1)*Q*(Q - #D) + (Fintype.card ι * (p-1))*E i := by ring
      _ = _ := by rw [hi]
  have hl : (p-1)^2 * left ≤
      6018307841 * 8 * ((p-1)*Q*(Q - #D) + (Q-1)*E i)^2 := by
    dsimp only [left]
    rw [← mul_assoc, mul_comm ((p-1)^2), mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 2)
  have ht : (p-1)^2 * right = 6032412800 * (p-1)^2 * Q * (2*Q - #D)^3 := by
    dsimp only [right]
    ring
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < (p-1)^2 from pow_pos (by omega) _)
    rw [ht]
    exact hl.trans hu
  · intro h
    rw [h, ht] at hl
    exact (hrigid (not_lt_of_ge hl)).imp_right (fun e => ⟨e.1, e.2.1⟩)

end GirFive
