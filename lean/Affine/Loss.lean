import Affine.Caps
import Affine.Reps

namespace GirFive

open Finset
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {A B D : Finset (ZMod p)}

private lemma loss_truncation (A B D : Finset (ZMod p)) (t : ℕ) :
    (∑ x : ZMod p, min t (reps A B x)) + joint A B D ≤ #A * #B + #D * t := by
  have hs := sum_le_sum (s := (univ : Finset (ZMod p))) (fun x _ =>
    show min t (reps A B x) + (if x ∈ D then reps A B x else 0) ≤
      reps A B x + (if x ∈ D then t else 0) from by
        by_cases hx : x ∈ D <;> simp only [hx, ite_true, ite_false] <;> omega)
  have hfilter (f : ZMod p → ℕ) :
      (∑ x : ZMod p, if x ∈ D then f x else 0) = ∑ x ∈ D, f x := by
    simp
  rw [sum_add_distrib, sum_add_distrib, hfilter, hfilter, reps_total] at hs
  simpa [joint] using hs

private lemma loss_square_div (n : ℕ) :
    n ^ 2 / 4 = (n / 2) * (n - n / 2) := by
  let t := n / 2
  change n ^ 2 / 4 = t * (n - t)
  have hn : n = 2 * t ∨ n = 2 * t + 1 := by dsimp [t]; omega
  rcases hn with hn | hn
  · have hs : n - t = t := by omega
    rw [hs, hn]
    have he : (2 * t) ^ 2 = 4 * (t * t) := by ring
    rw [he]
    omega
  · have hs : n - t = t + 1 := by omega
    rw [hs, hn]
    have he : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
    rw [he]
    omega

theorem sum_cap (pol : PollardAt p) (hf : Full A B D) (l : ℕ)
    (hl : #A + #B = 2*l) :
    joint A B D + (2*l-#D)^2/4 ≤ #A * #B := by
  have hbD : #B ≤ #D := card_le_card hf.right
  have haB : #A ≤ #B := hf.order
  have hcard : #(A ∪ (-B)) = #A + #B := by
    rw [card_union_of_disjoint hf.apart, card_neg]
  have hpbound : #A + #B ≤ p := by
    have h := card_le_univ (A ∪ (-B))
    rw [hcard, ZMod.card] at h
    exact h
  have hd : #D ≤ 2*l := by
    have hsub : D ⊆ A ∪ (-B) := by
      rw [hf.cover]
      exact subset_union_left
    have h := card_le_card hsub
    rw [hcard, hl] at h
    exact h
  let k := 2*l-#D
  let t := k/2
  have htk : t ≤ k := Nat.div_le_self _ _
  have hka : k ≤ #A := by dsimp [k]; omega
  have hta : t ≤ #A := htk.trans hka
  have htb : t ≤ #B := hta.trans haB
  have hpol := pol A B t hta htb
  rw [min_eq_right ((Nat.sub_le _ _).trans hpbound)] at hpol
  have hsplit : #A + #B - t = (k-t) + #D := by dsimp [k] at *; omega
  rw [hsplit] at hpol
  have hup := loss_truncation A B D t
  rw [loss_square_div]
  change joint A B D + t * (k-t) ≤ _
  nlinarith

private lemma loss_skew (hp : 3 ≤ p) (hf : Full A B D) (l : ℕ)
    (hl : #A + #B = 2*l) (hd : #D ≤ l+1)
    {x : ZMod p} (hx : x ∈ A) (hnx : -x ∈ A) : False := by
  have hsmall : #(D \ B) ≤ 1 := by
    rw [card_sdiff_of_subset hf.right]
    have := hf.order
    omega
  have hxB : x ∉ B := by
    intro h
    exact disjoint_left.mp hf.apart hnx (by simpa using h)
  have hnxB : -x ∉ B := by
    intro h
    exact disjoint_left.mp hf.apart hx (by simpa using h)
  have heq : x = -x := (card_le_one.mp hsmall) x
    (by simp [hf.left hx, hxB]) (-x) (by simp [hf.left hnx, hnxB])
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp h
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hdiv
    omega
  have hzero : x = 0 := by
    have hmul : (2 : ZMod p) * x = 0 := by linear_combination heq
    exact (mul_eq_zero.mp hmul).resolve_left htwo
  exact hf.zero (by simpa [hzero] using hf.left hx)

theorem skew_cap (hp : 3 ≤ p) (hf : Full A B D) (l : ℕ)
    (hl : #A + #B = 2*l) (hd : #D ≤ l+1) :
    joint A B D ≤ #D*(#D-1)/2 := by
  let S := (D ×ˢ D).filter fun yz => yz.2-yz.1 ∈ A
  let T := (D ×ˢ D).filter fun yz => yz.1-yz.2 ∈ A
  have hj : joint A B D ≤ #S := by
    rw [joint_pairs]
    apply card_le_card_of_injOn (fun ab : ZMod p × ZMod p => (ab.2, ab.1+ab.2))
    · intro ab hab
      have hm := mem_filter.mp hab
      have hab' := mem_product.mp hm.1
      apply mem_filter.mpr
      exact ⟨mem_product.mpr ⟨hf.right hab'.2, hm.2⟩, by simpa using hab'.1⟩
    · intro ab _ cd _ h
      have hb := congrArg Prod.fst h
      have hs := congrArg Prod.snd h
      apply Prod.ext
      · dsimp at hb hs
        linear_combination hs - hb
      · exact hb
  have hst : #S = #T := by
    apply card_bij (fun yz _ => Prod.swap yz)
    · intro yz hyz
      simpa [S, T, mem_filter, mem_product, and_assoc, and_left_comm, and_comm] using hyz
    · intro yz _ uv _ h
      exact Prod.swap_injective h
    · intro yz hyz
      exact ⟨Prod.swap yz, by simpa [S, T, mem_filter, mem_product,
        and_assoc, and_left_comm, and_comm] using hyz, Prod.swap_swap yz⟩
  have hdisj : Disjoint S T := by
    apply disjoint_left.mpr
    intro yz hs ht
    have hs' : yz.2-yz.1 ∈ A := (mem_filter.mp hs).2
    have ht' : -(yz.2-yz.1) ∈ A := by simpa [neg_sub] using (mem_filter.mp ht).2
    exact loss_skew hp hf l hl hd hs' ht'
  have hsub : S ∪ T ⊆ D.offDiag := by
    intro yz hyz
    have hzA : 0 ∉ A := fun h => hf.zero (hf.left h)
    have hh : yz.1 ∈ D ∧ yz.2 ∈ D ∧ yz.1 ≠ yz.2 := by
      rcases mem_union.mp hyz with h | h
      · have hh := mem_filter.mp h
        have hm := mem_product.mp hh.1
        refine ⟨hm.1, hm.2, ?_⟩
        intro he
        exact hzA (by simpa [he] using hh.2)
      · have hh := mem_filter.mp h
        have hm := mem_product.mp hh.1
        refine ⟨hm.1, hm.2, ?_⟩
        intro he
        exact hzA (by simpa [he] using hh.2)
    simpa [mem_offDiag] using hh
  have hbound := card_le_card hsub
  rw [card_union_of_disjoint hdisj, ← hst, offDiag_card] at hbound
  have hmul : #D * #D - #D = #D * (#D-1) := by simp [Nat.mul_sub_left_distrib]
  rw [hmul] at hbound
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
  omega

end GirFive
