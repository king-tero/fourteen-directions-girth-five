import Affine.Strict

namespace GirFive

private theorem square_floor (x : ℕ) : x ^ 2 ≤ 4 * (x ^ 2 / 4) + 1 := by
  have hx : x % 4 < 4 := Nat.mod_lt x (by omega)
  have hm : x ^ 2 % 4 ≤ 1 := by
    interval_cases h : x % 4 <;> norm_num [Nat.pow_mod, h]
  omega

private theorem energy_bound (n d l E : ℕ) (hd : d ≤ n)
    (hl : 2 * l ≤ n) (he : E + (2 * l - d) ^ 2 / 4 ≤ l ^ 2) :
    4 * E ≤ d * (2 * n - d) + 1 := by
  have hsub : 2 * n - d + d = 2 * n := by omega
  by_cases hdl : d ≤ 2 * l
  · have hs : 2 * l - d + d = 2 * l := Nat.sub_add_cancel hdl
    have hf := square_floor (2 * l - d)
    nlinarith
  · have hs : 2 * l - d = 0 := by omega
    simp only [hs, zero_pow (by decide : 2 ≠ 0), Nat.zero_div, Nat.add_zero] at he
    nlinarith

private theorem integer_tail (n Q d E : ℤ) (hn : 2 ≤ n)
    (hq : 80 * (n + 1) ≤ Q) (hd0 : 0 ≤ d) (hd : d ≤ n)
    (hE : 0 ≤ E) (hcap : 4 * E ≤ d * (2 * n - d) + 1) :
    6018307841 * 8 * (n * Q * (Q - d) + (Q - 1) * E) ^ 2 <
      6032412800 * n ^ 2 * Q * (2 * Q - d) ^ 3 := by
  have hn0 : 0 ≤ n := by omega
  have hQ : 0 ≤ Q := by omega
  have hQd : d ≤ Q := by omega
  have hQ1 : 1 ≤ Q := by omega
  let P := n * Q * (Q - d) + (Q - 1) * E
  let B := n * Q * (4 * Q - 3 * d)
  let D := n ^ 2 * Q * (2 * Q - d) ^ 3
  have hP0 : 0 ≤ P := by dsimp [P]; positivity
  have hB0 : 0 ≤ B := by
    have ht : 0 ≤ 4 * Q - 3 * d := by omega
    dsimp [B]; positivity
  have hrough : 16 * P ≤ 4 * B + Q * (n ^ 2 + 4) := by
    have hc := mul_nonneg hQ (sub_nonneg.mpr hcap)
    have hs := mul_nonneg hQ (sq_nonneg (n - 2 * d))
    dsimp [P, B]
    nlinarith only [hc, hs, hE]
  have hmargin : 954 * (n ^ 2 + 4) ≤ 4 * n * (4 * Q - 3 * d) := by
    have h1 := mul_nonneg hn0 (sub_nonneg.mpr hq)
    have h2 := mul_nonneg hn0 (sub_nonneg.mpr hd)
    have hs : 4 ≤ n ^ 2 := by nlinarith only [hn]
    nlinarith only [h1, h2, hs, hn]
  have hm : 954 * Q * (n ^ 2 + 4) ≤ 4 * B := by
    calc
      954 * Q * (n ^ 2 + 4) = Q * (954 * (n ^ 2 + 4)) := by ring
      _ ≤ Q * (4 * n * (4 * Q - 3 * d)) := mul_le_mul_of_nonneg_left hmargin hQ
      _ = 4 * B := by dsimp [B]; ring
  have hP : 3816 * P ≤ 955 * B := by
    nlinarith only [hrough, hm]
  have hbase : Q * (4 * Q - 3 * d) ^ 2 ≤ 2 * (2 * Q - d) ^ 3 := by
    have ht : 0 ≤ 3 * Q - 2 * d := by omega
    have h := mul_nonneg (sq_nonneg d) ht
    nlinarith only [h]
  have hB : B ^ 2 ≤ 2 * D := by
    have hnQ : 0 ≤ n ^ 2 * Q := by positivity
    calc
      B ^ 2 = (n ^ 2 * Q) * (Q * (4 * Q - 3 * d) ^ 2) := by dsimp [B]; ring
      _ ≤ (n ^ 2 * Q) * (2 * (2 * Q - d) ^ 3) := mul_le_mul_of_nonneg_left hbase hnQ
      _ = 2 * D := by dsimp [D]; ring
  have hs := mul_nonneg (sub_nonneg.mpr hP)
    (show 0 ≤ 955 * B + 3816 * P by positivity)
  have hD : 0 < D := by
    have hnpos : 0 < n := by omega
    have hQpos : 0 < Q := by omega
    have ht : 0 < 2 * Q - d := by omega
    dsimp [D]
    positivity
  have hfinal : 6018307841 * 8 * P ^ 2 < 6032412800 * D := by
    nlinarith only [hs, hB, hD, sq_nonneg P]
  simpa only [P, D, mul_assoc] using hfinal

/-- Uniform tail for the cleared squared density comparison. -/
theorem tail_bound (p Q d l E : ℕ) (hp : 3 ≤ p) (hq : 80 * p ≤ Q)
    (hd : d ≤ p - 1) (hl : 2 * l ≤ p - 1)
    (he : E + (2 * l - d) ^ 2 / 4 ≤ l ^ 2) : StrictWithin p Q d E := by
  let n := p - 1
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hd' : d ≤ n := hd
  have hl' : 2 * l ≤ n := hl
  have hq' : 80 * (n + 1) ≤ Q := by dsimp [n]; omega
  have hdq : d ≤ Q := by omega
  have hq1 : 1 ≤ Q := by omega
  have hd2q : d ≤ 2 * Q := by omega
  have hd2n : d ≤ 2 * n := by omega
  have hcap := energy_bound n d l E hd' hl' he
  zify [hd2n] at hcap
  have hnZ : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hqZ : (80 : ℤ) * (n + 1) ≤ Q := by exact_mod_cast hq'
  have hdZ : (d : ℤ) ≤ n := by exact_mod_cast hd'
  have h := integer_tail n Q d E hnZ hqZ (by positivity) hdZ (by positivity) hcap
  unfold StrictWithin
  zify [hdq, hq1, hd2q]
  exact h

end GirFive
