import InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport.BinaryEntropyCert

/-!
# Concrete Rational Certificate for `δ₁ = 3/100`, `δ₂ = 13/100`, `τ = 1/10`, `M = 10`

Machine-checked rational enclosures (via the 3-term `atanh` bounds in `BinaryEntropyCert.lean`)
certifying all inequalities of Claims 4–5.
-/

open InfoTheory InfoTheory.Bridge InfoTheory.Known

namespace InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport

private lemma div_le_of_bounds {a b ahi blo bhi : ℝ}
    (hblo : 0 < blo) (hlo : blo ≤ b) (hhi : b ≤ bhi) (ha : a ≤ ahi) :
    a / b ≤ if 0 ≤ ahi then ahi / blo else ahi / bhi := by
  have hb : 0 < b := lt_of_lt_of_le hblo hlo
  split_ifs with h0
  · exact le_trans (div_le_div_of_nonneg_right ha hb.le) (div_le_div_of_nonneg_left h0 hblo hlo)
  · push Not at h0
    have h1 : a / b ≤ ahi / b := div_le_div_of_nonneg_right ha hb.le
    have h2 : ahi / b ≤ ahi / bhi := by
      have hbhi : 0 < bhi := lt_of_lt_of_le hb hhi
      rw [div_le_div_iff₀ hb hbhi]
      nlinarith
    linarith

private lemma div_ge_of_bounds {a b alo blo bhi : ℝ}
    (hblo : 0 < blo) (hlo : blo ≤ b) (hhi : b ≤ bhi) (ha : alo ≤ a) (ha0 : 0 ≤ alo) :
    alo / bhi ≤ a / b := by
  have hb : 0 < b := lt_of_lt_of_le hblo hlo
  have hbhi : 0 < bhi := lt_of_lt_of_le hb hhi
  exact le_trans (div_le_div_of_nonneg_left ha0 hb hhi) (div_le_div_of_nonneg_right ha hb.le)

/-! ### 1. Pointwise Enclosures for `binaryEntropy` and `log2 ((1 - q) / q)` -/

private lemma hb_1_200 : (45413 / 1000000 : ℝ) ≤ binaryEntropy (1 / 200 : ℝ) ∧ binaryEntropy (1 / 200 : ℝ) ≤ (5677 / 125000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (1 / 200 : ℝ)) (u := (7 / 57 : ℝ)) (lo := (-2649159 / 500000 : ℝ)) (hi := (-5298317 / 1000000 : ℝ)) (-8 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (1 / 200 : ℝ)) (u := (1 / 399 : ℝ)) (lo := (-5013 / 1000000 : ℝ)) (hi := (-1253 / 250000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_1_100 : (10099 / 125000 : ℝ) ≤ binaryEntropy (1 / 100 : ℝ) ∧ binaryEntropy (1 / 100 : ℝ) ≤ (16159 / 200000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (1 / 100 : ℝ)) (u := (7 / 57 : ℝ)) (lo := (-4605171 / 1000000 : ℝ)) (hi := (-460517 / 100000 : ℝ)) (-7 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (1 / 100 : ℝ)) (u := (1 / 199 : ℝ)) (lo := (-10051 / 1000000 : ℝ)) (hi := (-201 / 20000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_7_400 : (63581 / 500000 : ℝ) ≤ binaryEntropy (7 / 400 : ℝ) ∧ binaryEntropy (7 / 400 : ℝ) ≤ (31791 / 250000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (7 / 400 : ℝ)) (u := (3 / 53 : ℝ)) (lo := (-809111 / 200000 : ℝ)) (hi := (-2022777 / 500000 : ℝ)) (-6 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (7 / 400 : ℝ)) (u := (7 / 793 : ℝ)) (lo := (-3531 / 200000 : ℝ)) (hi := (-8827 / 500000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_3_100 : (194391 / 1000000 : ℝ) ≤ binaryEntropy (3 / 100 : ℝ) ∧ binaryEntropy (3 / 100 : ℝ) ≤ (194393 / 1000000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (3 / 100 : ℝ)) (u := (1 / 49 : ℝ)) (lo := (-1753279 / 500000 : ℝ)) (hi := (-3506557 / 1000000 : ℝ)) (-5 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (3 / 100 : ℝ)) (u := (3 / 197 : ℝ)) (lo := (-1523 / 50000 : ℝ)) (hi := (-30459 / 1000000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_347_10000 : (217439 / 1000000 : ℝ) ≤ binaryEntropy (347 / 10000 : ℝ) ∧ binaryEntropy (347 / 10000 : ℝ) ≤ (108721 / 500000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (347 / 10000 : ℝ)) (u := (69 / 1319 : ℝ)) (lo := (-420127 / 125000 : ℝ)) (hi := (-672203 / 200000 : ℝ)) (-5 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (347 / 10000 : ℝ)) (u := (347 / 19653 : ℝ)) (lo := (-35317 / 1000000 : ℝ)) (hi := (-8829 / 250000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_197_5000 : (119767 / 500000 : ℝ) ≤ binaryEntropy (197 / 5000 : ℝ) ∧ binaryEntropy (197 / 5000 : ℝ) ≤ (14971 / 62500 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (197 / 5000 : ℝ)) (u := (163 / 1413 : ℝ)) (lo := (-323399 / 100000 : ℝ)) (hi := (-3233989 / 1000000 : ℝ)) (-5 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (197 / 5000 : ℝ)) (u := (197 / 9803 : ℝ)) (lo := (-20099 / 500000 : ℝ)) (hi := (-40197 / 1000000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_61_1250 : (70319 / 250000 : ℝ) ≤ binaryEntropy (61 / 1250 : ℝ) ∧ binaryEntropy (61 / 1250 : ℝ) ≤ (140639 / 500000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (61 / 1250 : ℝ)) (u := (137 / 1113 : ℝ)) (lo := (-120801 / 40000 : ℝ)) (hi := (-377503 / 125000 : ℝ)) (-4 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (61 / 1250 : ℝ)) (u := (61 / 2439 : ℝ)) (lo := (-50031 / 1000000 : ℝ)) (hi := (-5003 / 100000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_1_20 : (71599 / 250000 : ℝ) ≤ binaryEntropy (1 / 20 : ℝ) ∧ binaryEntropy (1 / 20 : ℝ) ≤ (143199 / 500000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (1 / 20 : ℝ)) (u := (1 / 9 : ℝ)) (lo := (-2995733 / 1000000 : ℝ)) (hi := (-748933 / 250000 : ℝ)) (-4 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (1 / 20 : ℝ)) (u := (1 / 39 : ℝ)) (lo := (-25647 / 500000 : ℝ)) (hi := (-51293 / 1000000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_107_2000 : (150541 / 500000 : ℝ) ≤ binaryEntropy (107 / 2000 : ℝ) ∧ binaryEntropy (107 / 2000 : ℝ) ≤ (75271 / 250000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (107 / 2000 : ℝ)) (u := (9 / 116 : ℝ)) (lo := (-1464037 / 500000 : ℝ)) (hi := (-2928073 / 1000000 : ℝ)) (-4 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (107 / 2000 : ℝ)) (u := (107 / 3893 : ℝ)) (lo := (-10997 / 200000 : ℝ)) (hi := (-6873 / 125000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_3_50 : (81861 / 250000 : ℝ) ≤ binaryEntropy (3 / 50 : ℝ) ∧ binaryEntropy (3 / 50 : ℝ) ≤ (163723 / 500000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (3 / 50 : ℝ)) (u := (1 / 49 : ℝ)) (lo := (-2813411 / 1000000 : ℝ)) (hi := (-281341 / 100000 : ℝ)) (-4 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (3 / 50 : ℝ)) (u := (3 / 97 : ℝ)) (lo := (-15469 / 250000 : ℝ)) (hi := (-99 / 1600 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_629_10000 : (6777 / 20000 : ℝ) ≤ binaryEntropy (629 / 10000 : ℝ) ∧ binaryEntropy (629 / 10000 : ℝ) ≤ (84713 / 250000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (629 / 10000 : ℝ)) (u := (2 / 627 : ℝ)) (lo := (-276621 / 100000 : ℝ)) (hi := (-2766209 / 1000000 : ℝ)) (-4 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (629 / 10000 : ℝ)) (u := (629 / 19371 : ℝ)) (lo := (-32483 / 500000 : ℝ)) (hi := (-12993 / 200000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_7_100 : (182961 / 500000 : ℝ) ≤ binaryEntropy (7 / 100 : ℝ) ∧ binaryEntropy (7 / 100 : ℝ) ≤ (14637 / 40000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (7 / 100 : ℝ)) (u := (3 / 53 : ℝ)) (lo := (-2659261 / 1000000 : ℝ)) (hi := (-132963 / 50000 : ℝ)) (-4 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (7 / 100 : ℝ)) (u := (7 / 193 : ℝ)) (lo := (-72571 / 1000000 : ℝ)) (hi := (-7257 / 100000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_77_1000 : (391519 / 1000000 : ℝ) ≤ binaryEntropy (77 / 1000 : ℝ) ∧ binaryEntropy (77 / 1000 : ℝ) ≤ (391521 / 1000000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (77 / 1000 : ℝ)) (u := (29 / 279 : ℝ)) (lo := (-51279 / 20000 : ℝ)) (hi := (-2563949 / 1000000 : ℝ)) (-4 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (77 / 1000 : ℝ)) (u := (77 / 1923 : ℝ)) (lo := (-80127 / 1000000 : ℝ)) (hi := (-40063 / 500000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_2_25 : (201089 / 500000 : ℝ) ≤ binaryEntropy (2 / 25 : ℝ) ∧ binaryEntropy (2 / 25 : ℝ) ≤ (20109 / 50000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (2 / 25 : ℝ)) (u := (7 / 57 : ℝ)) (lo := (-2525729 / 1000000 : ℝ)) (hi := (-78929 / 31250 : ℝ)) (-4 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (2 / 25 : ℝ)) (u := (1 / 24 : ℝ)) (lo := (-41691 / 500000 : ℝ)) (hi := (-83381 / 1000000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_817_10000 : (20407 / 50000 : ℝ) ≤ binaryEntropy (817 / 10000 : ℝ) ∧ binaryEntropy (817 / 10000 : ℝ) ≤ (408143 / 1000000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (817 / 10000 : ℝ)) (u := (96 / 721 : ℝ)) (lo := (-1252351 / 500000 : ℝ)) (hi := (-2504701 / 1000000 : ℝ)) (-4 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (817 / 10000 : ℝ)) (u := (817 / 19183 : ℝ)) (lo := (-5327 / 62500 : ℝ)) (hi := (-85231 / 1000000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_911_10000 : (44013 / 100000 : ℝ) ≤ binaryEntropy (911 / 10000 : ℝ) ∧ binaryEntropy (911 / 10000 : ℝ) ≤ (110033 / 250000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (911 / 10000 : ℝ)) (u := (339 / 2161 : ℝ)) (lo := (-1197899 / 500000 : ℝ)) (hi := (-598949 / 250000 : ℝ)) (-3 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (911 / 10000 : ℝ)) (u := (911 / 19089 : ℝ)) (lo := (-95521 / 1000000 : ℝ)) (hi := (-597 / 6250 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_1_10 : (234497 / 500000 : ℝ) ≤ binaryEntropy (1 / 10 : ℝ) ∧ binaryEntropy (1 / 10 : ℝ) ≤ (468997 / 1000000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (1 / 10 : ℝ)) (u := (1 / 9 : ℝ)) (lo := (-1151293 / 500000 : ℝ)) (hi := (-460517 / 200000 : ℝ)) (-3 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (1 / 10 : ℝ)) (u := (1 / 19 : ℝ)) (lo := (-105361 / 1000000 : ℝ)) (hi := (-1317 / 12500 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_263_2500 : (97053 / 200000 : ℝ) ≤ binaryEntropy (263 / 2500 : ℝ) ∧ binaryEntropy (263 / 2500 : ℝ) ≤ (485267 / 1000000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (263 / 2500 : ℝ)) (u := (99 / 1151 : ℝ)) (lo := (-562973 / 250000 : ℝ)) (hi := (-2251891 / 1000000 : ℝ)) (-3 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (263 / 2500 : ℝ)) (u := (263 / 4737 : ℝ)) (lo := (-27789 / 250000 : ℝ)) (hi := (-22231 / 200000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_31_250 : (2163 / 4000 : ℝ) ≤ binaryEntropy (31 / 250 : ℝ) ∧ binaryEntropy (31 / 250 : ℝ) ≤ (33797 / 62500 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (31 / 250 : ℝ)) (u := (1 / 249 : ℝ)) (lo := (-1043737 / 500000 : ℝ)) (hi := (-2087473 / 1000000 : ℝ)) (-3 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (31 / 250 : ℝ)) (u := (31 / 469 : ℝ)) (lo := (-13239 / 100000 : ℝ)) (hi := (-132389 / 1000000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_1261_10000 : (136661 / 250000 : ℝ) ≤ binaryEntropy (1261 / 10000 : ℝ) ∧ binaryEntropy (1261 / 10000 : ℝ) ≤ (273323 / 500000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (1261 / 10000 : ℝ)) (u := (11 / 2511 : ℝ)) (lo := (-2070681 / 1000000 : ℝ)) (hi := (-51767 / 25000 : ℝ)) (-3 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (1261 / 10000 : ℝ)) (u := (1261 / 18739 : ℝ)) (lo := (-13479 / 100000 : ℝ)) (hi := (-134789 / 1000000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_13_100 : (557437 / 1000000 : ℝ) ≤ binaryEntropy (13 / 100 : ℝ) ∧ binaryEntropy (13 / 100 : ℝ) ≤ (1742 / 3125 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (13 / 100 : ℝ)) (u := (1 / 51 : ℝ)) (lo := (-2040221 / 1000000 : ℝ)) (hi := (-102011 / 50000 : ℝ)) (-3 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (13 / 100 : ℝ)) (u := (13 / 187 : ℝ)) (lo := (-139263 / 1000000 : ℝ)) (hi := (-69631 / 500000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_1337_10000 : (283749 / 500000 : ℝ) ≤ binaryEntropy (1337 / 10000 : ℝ) ∧ binaryEntropy (1337 / 10000 : ℝ) ≤ (567501 / 1000000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (1337 / 10000 : ℝ)) (u := (87 / 2587 : ℝ)) (lo := (-2012157 / 1000000 : ℝ)) (hi := (-503039 / 250000 : ℝ)) (-3 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (1337 / 10000 : ℝ)) (u := (1337 / 18663 : ℝ)) (lo := (-5741 / 40000 : ℝ)) (hi := (-35881 / 250000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_687_5000 : (144347 / 250000 : ℝ) ≤ binaryEntropy (687 / 5000 : ℝ) ∧ binaryEntropy (687 / 5000 : ℝ) ≤ (57739 / 100000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (687 / 5000 : ℝ)) (u := (31 / 656 : ℝ)) (lo := (-1984859 / 1000000 : ℝ)) (hi := (-992429 / 500000 : ℝ)) (-3 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (687 / 5000 : ℝ)) (u := (687 / 9313 : ℝ)) (lo := (-29561 / 200000 : ℝ)) (hi := (-36951 / 250000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_357_2500 : (147881 / 250000 : ℝ) ≤ binaryEntropy (357 / 2500 : ℝ) ∧ binaryEntropy (357 / 2500 : ℝ) ≤ (591527 / 1000000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (357 / 2500 : ℝ)) (u := (89 / 1339 : ℝ)) (lo := (-1946311 / 1000000 : ℝ)) (hi := (-194631 / 100000 : ℝ)) (-3 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (357 / 2500 : ℝ)) (u := (357 / 4643 : ℝ)) (lo := (-30817 / 200000 : ℝ)) (hi := (-38521 / 250000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_2859_20000 : (73989 / 125000 : ℝ) ≤ binaryEntropy (2859 / 20000 : ℝ) ∧ binaryEntropy (2859 / 20000 : ℝ) ≤ (118383 / 200000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (2859 / 20000 : ℝ)) (u := (359 / 5359 : ℝ)) (lo := (-1945261 / 1000000 : ℝ)) (hi := (-97263 / 50000 : ℝ)) (-3 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (2859 / 20000 : ℝ)) (u := (2859 / 37141 : ℝ)) (lo := (-7713 / 50000 : ℝ)) (hi := (-154259 / 1000000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_297_2000 : (75759 / 125000 : ℝ) ≤ binaryEntropy (297 / 2000 : ℝ) ∧ binaryEntropy (297 / 2000 : ℝ) ≤ (24243 / 40000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (297 / 2000 : ℝ)) (u := (47 / 547 : ℝ)) (lo := (-1907171 / 1000000 : ℝ)) (hi := (-190717 / 100000 : ℝ)) (-3 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (297 / 2000 : ℝ)) (u := (297 / 3703 : ℝ)) (lo := (-40189 / 250000 : ℝ)) (hi := (-32151 / 200000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_761_5000 : (615317 / 1000000 : ℝ) ≤ binaryEntropy (761 / 5000 : ℝ) ∧ binaryEntropy (761 / 5000 : ℝ) ≤ (15383 / 25000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (761 / 5000 : ℝ)) (u := (68 / 693 : ℝ)) (lo := (-5883 / 3125 : ℝ)) (hi := (-1882559 / 1000000 : ℝ)) (-3 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (761 / 5000 : ℝ)) (u := (761 / 9239 : ℝ)) (lo := (-165111 / 1000000 : ℝ)) (hi := (-16511 / 100000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_1559_10000 : (624409 / 1000000 : ℝ) ≤ binaryEntropy (1559 / 10000 : ℝ) ∧ binaryEntropy (1559 / 10000 : ℝ) ≤ (156103 / 250000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (1559 / 10000 : ℝ)) (u := (309 / 2809 : ℝ)) (lo := (-1858541 / 1000000 : ℝ)) (hi := (-92927 / 50000 : ℝ)) (-3 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (1559 / 10000 : ℝ)) (u := (1559 / 18441 : ℝ)) (lo := (-33897 / 200000 : ℝ)) (hi := (-42371 / 250000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_399_2500 : (633351 / 1000000 : ℝ) ≤ binaryEntropy (399 / 2500 : ℝ) ∧ binaryEntropy (399 / 2500 : ℝ) ≤ (633353 / 1000000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (399 / 2500 : ℝ)) (u := (173 / 1423 : ℝ)) (lo := (-367017 / 200000 : ℝ)) (hi := (-458771 / 250000 : ℝ)) (-3 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (399 / 2500 : ℝ)) (u := (399 / 4601 : ℝ)) (lo := (-86939 / 500000 : ℝ)) (hi := (-173877 / 1000000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_3229_20000 : (318883 / 500000 : ℝ) ≤ binaryEntropy (3229 / 20000 : ℝ) ∧ binaryEntropy (3229 / 20000 : ℝ) ≤ (637769 / 1000000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (3229 / 20000 : ℝ)) (u := (729 / 5729 : ℝ)) (lo := (-45589 / 25000 : ℝ)) (hi := (-1823559 / 1000000 : ℝ)) (-3 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (3229 / 20000 : ℝ)) (u := (3229 / 36771 : ℝ)) (lo := (-88041 / 500000 : ℝ)) (hi := (-176081 / 1000000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_167_1000 : (325397 / 500000 : ℝ) ≤ binaryEntropy (167 / 1000 : ℝ) ∧ binaryEntropy (167 / 1000 : ℝ) ≤ (650797 / 1000000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (167 / 1000 : ℝ)) (u := (21 / 146 : ℝ)) (lo := (-894881 / 500000 : ℝ)) (hi := (-1789761 / 1000000 : ℝ)) (-3 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (167 / 1000 : ℝ)) (u := (167 / 1833 : ℝ)) (lo := (-91361 / 500000 : ℝ)) (hi := (-182721 / 1000000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_17_100 : (657703 / 1000000 : ℝ) ≤ binaryEntropy (17 / 100 : ℝ) ∧ binaryEntropy (17 / 100 : ℝ) ≤ (328853 / 500000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (17 / 100 : ℝ)) (u := (9 / 59 : ℝ)) (lo := (-885979 / 500000 : ℝ)) (hi := (-442989 / 250000 : ℝ)) (-3 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (17 / 100 : ℝ)) (u := (17 / 183 : ℝ)) (lo := (-18633 / 100000 : ℝ)) (hi := (-186329 / 1000000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_171_1000 : (329993 / 500000 : ℝ) ≤ binaryEntropy (171 / 1000 : ℝ) ∧ binaryEntropy (171 / 1000 : ℝ) ≤ (659989 / 1000000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (171 / 1000 : ℝ)) (u := (23 / 148 : ℝ)) (lo := (-1766093 / 1000000 : ℝ)) (hi := (-1766091 / 1000000 : ℝ)) (-3 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (171 / 1000 : ℝ)) (u := (171 / 1829 : ℝ)) (lo := (-11721 / 62500 : ℝ)) (hi := (-37507 / 200000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_109_625 : (66767 / 100000 : ℝ) ≤ binaryEntropy (109 / 625 : ℝ) ∧ binaryEntropy (109 / 625 : ℝ) ≤ (667673 / 1000000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (109 / 625 : ℝ)) (u := (247 / 1497 : ℝ)) (lo := (-349281 / 200000 : ℝ)) (hi := (-1746403 / 1000000 : ℝ)) (-3 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (109 / 625 : ℝ)) (u := (109 / 1141 : ℝ)) (lo := (-38329 / 200000 : ℝ)) (hi := (-47911 / 250000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_1781_10000 : (675901 / 1000000 : ℝ) ≤ binaryEntropy (1781 / 10000 : ℝ) ∧ binaryEntropy (1781 / 10000 : ℝ) ≤ (10561 / 15625 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (1781 / 10000 : ℝ)) (u := (719 / 4281 : ℝ)) (lo := (-1725411 / 1000000 : ℝ)) (hi := (-53919 / 31250 : ℝ)) (-2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (1781 / 10000 : ℝ)) (u := (1781 / 18219 : ℝ)) (lo := (-196137 / 1000000 : ℝ)) (hi := (-24517 / 125000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_909_5000 : (341999 / 500000 : ℝ) ≤ binaryEntropy (909 / 5000 : ℝ) ∧ binaryEntropy (909 / 5000 : ℝ) ≤ (171 / 250 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (909 / 5000 : ℝ)) (u := (341 / 2159 : ℝ)) (lo := (-1704849 / 1000000 : ℝ)) (hi := (-1704847 / 1000000 : ℝ)) (-2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (909 / 5000 : ℝ)) (u := (909 / 9091 : ℝ)) (lo := (-200649 / 1000000 : ℝ)) (hi := (-25081 / 125000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_473_2500 : (699793 / 1000000 : ℝ) ≤ binaryEntropy (473 / 2500 : ℝ) ∧ binaryEntropy (473 / 2500 : ℝ) ≤ (174949 / 250000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (473 / 2500 : ℝ)) (u := (76 / 549 : ℝ)) (lo := (-1664951 / 1000000 : ℝ)) (hi := (-33299 / 20000 : ℝ)) (-2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (473 / 2500 : ℝ)) (u := (473 / 4527 : ℝ)) (lo := (-104867 / 500000 : ℝ)) (hi := (-209733 / 1000000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_949_5000 : (175263 / 250000 : ℝ) ≤ binaryEntropy (949 / 5000 : ℝ) ∧ binaryEntropy (949 / 5000 : ℝ) ≤ (140211 / 200000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (949 / 5000 : ℝ)) (u := (301 / 2199 : ℝ)) (lo := (-332357 / 200000 : ℝ)) (hi := (-207723 / 125000 : ℝ)) (-2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (949 / 5000 : ℝ)) (u := (949 / 9051 : ℝ)) (lo := (-8419 / 40000 : ℝ)) (hi := (-105237 / 500000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_389_2000 : (71079 / 100000 : ℝ) ≤ binaryEntropy (389 / 2000 : ℝ) ∧ binaryEntropy (389 / 2000 : ℝ) ≤ (710793 / 1000000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (389 / 2000 : ℝ)) (u := (111 / 889 : ℝ)) (lo := (-409331 / 250000 : ℝ)) (hi := (-818661 / 500000 : ℝ)) (-2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (389 / 2000 : ℝ)) (u := (389 / 3611 : ℝ)) (lo := (-216293 / 1000000 : ℝ)) (hi := (-54073 / 250000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_983_5000 : (357537 / 500000 : ℝ) ≤ binaryEntropy (983 / 5000 : ℝ) ∧ binaryEntropy (983 / 5000 : ℝ) ≤ (715077 / 1000000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (983 / 5000 : ℝ)) (u := (267 / 2233 : ℝ)) (lo := (-325317 / 200000 : ℝ)) (hi := (-1626583 / 1000000 : ℝ)) (-2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (983 / 5000 : ℝ)) (u := (983 / 9017 : ℝ)) (lo := (-218903 / 1000000 : ℝ)) (hi := (-109451 / 500000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_51_250 : (11404 / 15625 : ℝ) ≤ binaryEntropy (51 / 250 : ℝ) ∧ binaryEntropy (51 / 250 : ℝ) ≤ (364929 / 500000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (51 / 250 : ℝ)) (u := (23 / 227 : ℝ)) (lo := (-397409 / 250000 : ℝ)) (hi := (-317927 / 200000 : ℝ)) (-2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (51 / 250 : ℝ)) (u := (51 / 449 : ℝ)) (lo := (-228157 / 1000000 : ℝ)) (hi := (-57039 / 250000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_1043_5000 : (738797 / 1000000 : ℝ) ≤ binaryEntropy (1043 / 5000 : ℝ) ∧ binaryEntropy (1043 / 5000 : ℝ) ≤ (738799 / 1000000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (1043 / 5000 : ℝ)) (u := (207 / 2293 : ℝ)) (lo := (-1567337 / 1000000 : ℝ)) (hi := (-195917 / 125000 : ℝ)) (-2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (1043 / 5000 : ℝ)) (u := (1043 / 8957 : ℝ)) (lo := (-7311 / 31250 : ℝ)) (hi := (-233951 / 1000000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_21_100 : (370741 / 500000 : ℝ) ≤ binaryEntropy (21 / 100 : ℝ) ∧ binaryEntropy (21 / 100 : ℝ) ≤ (185371 / 250000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (21 / 100 : ℝ)) (u := (2 / 23 : ℝ)) (lo := (-195081 / 125000 : ℝ)) (hi := (-1560647 / 1000000 : ℝ)) (-2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (21 / 100 : ℝ)) (u := (21 / 179 : ℝ)) (lo := (-235723 / 1000000 : ℝ)) (hi := (-117861 / 500000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_1057_5000 : (744149 / 1000000 : ℝ) ≤ binaryEntropy (1057 / 5000 : ℝ) ∧ binaryEntropy (1057 / 5000 : ℝ) ≤ (93019 / 125000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (1057 / 5000 : ℝ)) (u := (193 / 2307 : ℝ)) (lo := (-388501 / 250000 : ℝ)) (hi := (-1554003 / 1000000 : ℝ)) (-2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (1057 / 5000 : ℝ)) (u := (1057 / 8943 : ℝ)) (lo := (-237497 / 1000000 : ℝ)) (hi := (-47499 / 200000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_547_2500 : (47373 / 62500 : ℝ) ≤ binaryEntropy (547 / 2500 : ℝ) ∧ binaryEntropy (547 / 2500 : ℝ) ≤ (189493 / 250000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (547 / 2500 : ℝ)) (u := (39 / 586 : ℝ)) (lo := (-759799 / 500000 : ℝ)) (hi := (-1519597 / 1000000 : ℝ)) (-2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (547 / 2500 : ℝ)) (u := (547 / 4453 : ℝ)) (lo := (-9877 / 40000 : ℝ)) (hi := (-246923 / 1000000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_1131_5000 : (385663 / 500000 : ℝ) ≤ binaryEntropy (1131 / 5000 : ℝ) ∧ binaryEntropy (1131 / 5000 : ℝ) ≤ (771329 / 1000000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (1131 / 5000 : ℝ)) (u := (119 / 2381 : ℝ)) (lo := (-23224 / 15625 : ℝ)) (hi := (-297267 / 200000 : ℝ)) (-2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (1131 / 5000 : ℝ)) (u := (1131 / 8869 : ℝ)) (lo := (-128221 / 500000 : ℝ)) (hi := (-256441 / 1000000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_2373_10000 : (19763 / 25000 : ℝ) ≤ binaryEntropy (2373 / 10000 : ℝ) ∧ binaryEntropy (2373 / 10000 : ℝ) ≤ (790523 / 1000000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (2373 / 10000 : ℝ)) (u := (127 / 4873 : ℝ)) (lo := (-1438431 / 1000000 : ℝ)) (hi := (-143843 / 100000 : ℝ)) (-2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (2373 / 10000 : ℝ)) (u := (2373 / 17627 : ℝ)) (lo := (-270891 / 1000000 : ℝ)) (hi := (-27089 / 100000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_1231_5000 : (402599 / 500000 : ℝ) ≤ binaryEntropy (1231 / 5000 : ℝ) ∧ binaryEntropy (1231 / 5000 : ℝ) ≤ (805201 / 1000000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (1231 / 5000 : ℝ)) (u := (19 / 2481 : ℝ)) (lo := (-350403 / 250000 : ℝ)) (hi := (-1401611 / 1000000 : ℝ)) (-2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (1231 / 5000 : ℝ)) (u := (1231 / 8769 : ℝ)) (lo := (-282629 / 1000000 : ℝ)) (hi := (-282627 / 1000000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_1_4 : (202819 / 250000 : ℝ) ≤ binaryEntropy (1 / 4 : ℝ) ∧ binaryEntropy (1 / 4 : ℝ) ≤ (10141 / 12500 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (1 / 4 : ℝ)) (u := (0 : ℝ)) (lo := (-277259 / 200000 : ℝ)) (hi := (-693147 / 500000 : ℝ)) (-2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (1 / 4 : ℝ)) (u := (1 / 7 : ℝ)) (lo := (-287683 / 1000000 : ℝ)) (hi := (-287681 / 1000000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_1279_5000 : (820341 / 1000000 : ℝ) ≤ binaryEntropy (1279 / 5000 : ℝ) ∧ binaryEntropy (1279 / 5000 : ℝ) ≤ (820343 / 1000000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (1279 / 5000 : ℝ)) (u := (29 / 2529 : ℝ)) (lo := (-8521 / 6250 : ℝ)) (hi := (-1363359 / 1000000 : ℝ)) (-2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (1279 / 5000 : ℝ)) (u := (1279 / 8721 : ℝ)) (lo := (-147723 / 500000 : ℝ)) (hi := (-59089 / 200000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_27_100 : (841463 / 1000000 : ℝ) ≤ binaryEntropy (27 / 100 : ℝ) ∧ binaryEntropy (27 / 100 : ℝ) ≤ (420733 / 500000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (27 / 100 : ℝ)) (u := (1 / 26 : ℝ)) (lo := (-654667 / 500000 : ℝ)) (hi := (-1309333 / 1000000 : ℝ)) (-2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (27 / 100 : ℝ)) (u := (27 / 173 : ℝ)) (lo := (-314711 / 1000000 : ℝ)) (hi := (-31471 / 100000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_139_500 : (85271 / 100000 : ℝ) ≤ binaryEntropy (139 / 500 : ℝ) ∧ binaryEntropy (139 / 500 : ℝ) ≤ (852713 / 1000000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (139 / 500 : ℝ)) (u := (7 / 132 : ℝ)) (lo := (-256027 / 200000 : ℝ)) (hi := (-640067 / 500000 : ℝ)) (-2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (139 / 500 : ℝ)) (u := (139 / 861 : ℝ)) (lo := (-325731 / 1000000 : ℝ)) (hi := (-325729 / 1000000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_1427_5000 : (862703 / 1000000 : ℝ) ≤ binaryEntropy (1427 / 5000 : ℝ) ∧ binaryEntropy (1427 / 5000 : ℝ) ≤ (431353 / 500000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (1427 / 5000 : ℝ)) (u := (177 / 2677 : ℝ)) (lo := (-156733 / 125000 : ℝ)) (hi := (-1253863 / 1000000 : ℝ)) (-2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (1427 / 5000 : ℝ)) (u := (1427 / 8573 : ℝ)) (lo := (-336033 / 1000000 : ℝ)) (hi := (-336031 / 1000000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_1501_5000 : (440767 / 500000 : ℝ) ≤ binaryEntropy (1501 / 5000 : ℝ) ∧ binaryEntropy (1501 / 5000 : ℝ) ≤ (881537 / 1000000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (1501 / 5000 : ℝ)) (u := (251 / 2751 : ℝ)) (lo := (-1203307 / 1000000 : ℝ)) (hi := (-601653 / 500000 : ℝ)) (-2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_pos (r := 1 - (1501 / 5000 : ℝ)) (u := (999 / 5999 : ℝ)) (lo := (-178481 / 500000 : ℝ)) (hi := (-2231 / 6250 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_39_125 : (223867 / 250000 : ℝ) ≤ binaryEntropy (39 / 125 : ℝ) ∧ binaryEntropy (39 / 125 : ℝ) ≤ (895471 / 1000000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (39 / 125 : ℝ)) (u := (31 / 281 : ℝ)) (lo := (-1164753 / 1000000 : ℝ)) (hi := (-72797 / 62500 : ℝ)) (-2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_pos (r := 1 - (39 / 125 : ℝ)) (u := (47 / 297 : ℝ)) (lo := (-23373 / 62500 : ℝ)) (hi := (-186983 / 500000 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_63_200 : (44943 / 50000 : ℝ) ≤ binaryEntropy (63 / 200 : ℝ) ∧ binaryEntropy (63 / 200 : ℝ) ≤ (898863 / 1000000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (63 / 200 : ℝ)) (u := (13 / 113 : ℝ)) (lo := (-1155183 / 1000000 : ℝ)) (hi := (-577591 / 500000 : ℝ)) (-2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_pos (r := 1 - (63 / 200 : ℝ)) (u := (37 / 237 : ℝ)) (lo := (-189169 / 500000 : ℝ)) (hi := (-11823 / 31250 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_8_25 : (45219 / 50000 : ℝ) ≤ binaryEntropy (8 / 25 : ℝ) ∧ binaryEntropy (8 / 25 : ℝ) ≤ (14131 / 15625 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (8 / 25 : ℝ)) (u := (7 / 57 : ℝ)) (lo := (-227887 / 200000 : ℝ)) (hi := (-569717 / 500000 : ℝ)) (-2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_pos (r := 1 - (8 / 25 : ℝ)) (u := (9 / 59 : ℝ)) (lo := (-6026 / 15625 : ℝ)) (hi := (-192831 / 500000 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_3261_10000 : (910891 / 1000000 : ℝ) ≤ binaryEntropy (3261 / 10000 : ℝ) ∧ binaryEntropy (3261 / 10000 : ℝ) ≤ (455447 / 500000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (3261 / 10000 : ℝ)) (u := (761 / 5761 : ℝ)) (lo := (-140069 / 125000 : ℝ)) (hi := (-1120551 / 1000000 : ℝ)) (-2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_pos (r := 1 - (3261 / 10000 : ℝ)) (u := (1739 / 11739 : ℝ)) (lo := (-15787 / 40000 : ℝ)) (hi := (-394673 / 1000000 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_1649_5000 : (914721 / 1000000 : ℝ) ≤ binaryEntropy (1649 / 5000 : ℝ) ∧ binaryEntropy (1649 / 5000 : ℝ) ≤ (228681 / 250000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (1649 / 5000 : ℝ)) (u := (399 / 2899 : ℝ)) (lo := (-110927 / 100000 : ℝ)) (hi := (-277317 / 250000 : ℝ)) (-2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_pos (r := 1 - (1649 / 5000 : ℝ)) (u := (851 / 5851 : ℝ)) (lo := (-20009 / 50000 : ℝ)) (hi := (-400179 / 1000000 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_44_125 : (5849 / 6250 : ℝ) ≤ binaryEntropy (44 / 125 : ℝ) ∧ binaryEntropy (44 / 125 : ℝ) ≤ (935843 / 1000000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (44 / 125 : ℝ)) (u := (51 / 301 : ℝ)) (lo := (-522063 / 500000 : ℝ)) (hi := (-261031 / 250000 : ℝ)) (-2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_pos (r := 1 - (44 / 125 : ℝ)) (u := (37 / 287 : ℝ)) (lo := (-86773 / 200000 : ℝ)) (hi := (-54233 / 125000 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_9_25 : (471341 / 500000 : ℝ) ≤ binaryEntropy (9 / 25 : ℝ) ∧ binaryEntropy (9 / 25 : ℝ) ≤ (188537 / 200000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (9 / 25 : ℝ)) (u := (7 / 43 : ℝ)) (lo := (-255413 / 250000 : ℝ)) (hi := (-20433 / 20000 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_pos (r := 1 - (9 / 25 : ℝ)) (u := (7 / 57 : ℝ)) (lo := (-27893 / 62500 : ℝ)) (hi := (-446287 / 1000000 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_917_2500 : (948181 / 1000000 : ℝ) ≤ binaryEntropy (917 / 2500 : ℝ) ∧ binaryEntropy (917 / 2500 : ℝ) ≤ (189637 / 200000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (917 / 2500 : ℝ)) (u := (333 / 2167 : ℝ)) (lo := (-1002939 / 1000000 : ℝ)) (hi := (-1002937 / 1000000 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_pos (r := 1 - (917 / 2500 : ℝ)) (u := (333 / 2833 : ℝ)) (lo := (-45697 / 100000 : ℝ)) (hi := (-57121 / 125000 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_37_100 : (95067 / 100000 : ℝ) ≤ binaryEntropy (37 / 100 : ℝ) ∧ binaryEntropy (37 / 100 : ℝ) ≤ (950673 / 1000000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (37 / 100 : ℝ)) (u := (13 / 87 : ℝ)) (lo := (-994253 / 1000000 : ℝ)) (hi := (-994251 / 1000000 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_pos (r := 1 - (37 / 100 : ℝ)) (u := (13 / 113 : ℝ)) (lo := (-115509 / 250000 : ℝ)) (hi := (-92407 / 200000 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_1889_5000 : (119559 / 125000 : ℝ) ≤ binaryEntropy (1889 / 5000 : ℝ) ∧ binaryEntropy (1889 / 5000 : ℝ) ≤ (38259 / 40000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (1889 / 5000 : ℝ)) (u := (611 / 4389 : ℝ)) (lo := (-973391 / 1000000 : ℝ)) (hi := (-97339 / 100000 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_pos (r := 1 - (1889 / 5000 : ℝ)) (u := (611 / 5611 : ℝ)) (lo := (-237247 / 500000 : ℝ)) (hi := (-474493 / 1000000 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_3779_10000 : (14946 / 15625 : ℝ) ≤ binaryEntropy (3779 / 10000 : ℝ) ∧ binaryEntropy (3779 / 10000 : ℝ) ≤ (956547 / 1000000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (3779 / 10000 : ℝ)) (u := (1221 / 8779 : ℝ)) (lo := (-486563 / 500000 : ℝ)) (hi := (-1557 / 1600 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_pos (r := 1 - (3779 / 10000 : ℝ)) (u := (1221 / 11221 : ℝ)) (lo := (-94931 / 200000 : ℝ)) (hi := (-237327 / 500000 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_153_400 : (239947 / 250000 : ℝ) ≤ binaryEntropy (153 / 400 : ℝ) ∧ binaryEntropy (153 / 400 : ℝ) ≤ (95979 / 100000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (153 / 400 : ℝ)) (u := (47 / 353 : ℝ)) (lo := (-961027 / 1000000 : ℝ)) (hi := (-480513 / 500000 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_pos (r := 1 - (153 / 400 : ℝ)) (u := (47 / 447 : ℝ)) (lo := (-482077 / 1000000 : ℝ)) (hi := (-120519 / 250000 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_389_1000 : (19283 / 20000 : ℝ) ≤ binaryEntropy (389 / 1000 : ℝ) ∧ binaryEntropy (389 / 1000 : ℝ) ≤ (120519 / 125000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (389 / 1000 : ℝ)) (u := (111 / 889 : ℝ)) (lo := (-59011 / 62500 : ℝ)) (hi := (-37767 / 40000 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_pos (r := 1 - (389 / 1000 : ℝ)) (u := (111 / 1111 : ℝ)) (lo := (-492659 / 1000000 : ℝ)) (hi := (-246329 / 500000 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_991_2500 : (242201 / 250000 : ℝ) ≤ binaryEntropy (991 / 2500 : ℝ) ∧ binaryEntropy (991 / 2500 : ℝ) ≤ (968807 / 1000000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (991 / 2500 : ℝ)) (u := (259 / 2241 : ℝ)) (lo := (-231333 / 250000 : ℝ)) (hi := (-925331 / 1000000 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_pos (r := 1 - (991 / 2500 : ℝ)) (u := (259 / 2759 : ℝ)) (lo := (-126211 / 250000 : ℝ)) (hi := (-504843 / 1000000 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_2019_5000 : (973129 / 1000000 : ℝ) ≤ binaryEntropy (2019 / 5000 : ℝ) ∧ binaryEntropy (2019 / 5000 : ℝ) ≤ (243283 / 250000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (2019 / 5000 : ℝ)) (u := (481 / 4519 : ℝ)) (lo := (-226709 / 250000 : ℝ)) (hi := (-181367 / 200000 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_pos (r := 1 - (2019 / 5000 : ℝ)) (u := (481 / 5481 : ℝ)) (lo := (-25859 / 50000 : ℝ)) (hi := (-517179 / 1000000 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_859_2000 : (98561 / 100000 : ℝ) ≤ binaryEntropy (859 / 2000 : ℝ) ∧ binaryEntropy (859 / 2000 : ℝ) ≤ (985613 / 1000000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (859 / 2000 : ℝ)) (u := (141 / 1859 : ℝ)) (lo := (-422567 / 500000 : ℝ)) (hi := (-845133 / 1000000 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_pos (r := 1 - (859 / 2000 : ℝ)) (u := (141 / 2141 : ℝ)) (lo := (-561243 / 1000000 : ℝ)) (hi := (-280621 / 500000 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_4297_10000 : (985691 / 1000000 : ℝ) ≤ binaryEntropy (4297 / 10000 : ℝ) ∧ binaryEntropy (4297 / 10000 : ℝ) ≤ (492847 / 500000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (4297 / 10000 : ℝ)) (u := (703 / 9297 : ℝ)) (lo := (-211167 / 250000 : ℝ)) (hi := (-844667 / 1000000 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_pos (r := 1 - (4297 / 10000 : ℝ)) (u := (703 / 10703 : ℝ)) (lo := (-561593 / 1000000 : ℝ)) (hi := (-70199 / 125000 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_1109_2500 : (990801 / 1000000 : ℝ) ≤ binaryEntropy (1109 / 2500 : ℝ) ∧ binaryEntropy (1109 / 2500 : ℝ) ≤ (990803 / 1000000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (1109 / 2500 : ℝ)) (u := (141 / 2359 : ℝ)) (lo := (-812833 / 1000000 : ℝ)) (hi := (-25401 / 31250 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_pos (r := 1 - (1109 / 2500 : ℝ)) (u := (141 / 2641 : ℝ)) (lo := (-146567 / 250000 : ℝ)) (hi := (-586267 / 1000000 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_1139_2500 : (15536 / 15625 : ℝ) ≤ binaryEntropy (1139 / 2500 : ℝ) ∧ binaryEntropy (1139 / 2500 : ℝ) ≤ (497153 / 500000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (1139 / 2500 : ℝ)) (u := (111 / 2389 : ℝ)) (lo := (-786141 / 1000000 : ℝ)) (hi := (-39307 / 50000 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_pos (r := 1 - (1139 / 2500 : ℝ)) (u := (111 / 2611 : ℝ)) (lo := (-76009 / 125000 : ℝ)) (hi := (-608071 / 1000000 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hb_2389_5000 : (62411 / 62500 : ℝ) ≤ binaryEntropy (2389 / 5000 : ℝ) ∧ binaryEntropy (2389 / 5000 : ℝ) ≤ (998579 / 1000000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (2389 / 5000 : ℝ)) (u := (111 / 4889 : ℝ)) (lo := (-184641 / 250000 : ℝ)) (hi := (-738563 / 1000000 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_pos (r := 1 - (2389 / 5000 : ℝ)) (u := (111 / 5111 : ℝ)) (lo := (-129941 / 200000 : ℝ)) (hi := (-81213 / 125000 : ℝ)) (-1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hpb_1_200 : (7636623 / 1000000 : ℝ) ≤ log2 ((1 - (1 / 200 : ℝ)) / (1 / 200 : ℝ)) ∧ log2 ((1 - (1 / 200 : ℝ)) / (1 / 200 : ℝ)) ≤ (61093 / 8000 : ℝ) :=
  log2_ratio_bounds_of_log (q := (1 / 200 : ℝ)) (log_bounds_dyadic_neg (r := (1 - (1 / 200 : ℝ)) / (1 / 200 : ℝ)) (u := (57 / 455 : ℝ)) (lo := (661663 / 125000 : ℝ)) (hi := (1058661 / 200000 : ℝ)) (8 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hpb_7_400 : (5811029 / 1000000 : ℝ) ≤ log2 ((1 - (7 / 400 : ℝ)) / (7 / 400 : ℝ)) ∧ log2 ((1 - (7 / 400 : ℝ)) / (7 / 400 : ℝ)) ≤ (726379 / 125000 : ℝ) :=
  log2_ratio_bounds_of_log (q := (7 / 400 : ℝ)) (log_bounds_dyadic_neg (r := (1 - (7 / 400 : ℝ)) / (7 / 400 : ℝ)) (u := (55 / 841 : ℝ)) (lo := (4027899 / 1000000 : ℝ)) (hi := (40279 / 10000 : ℝ)) (6 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hpb_3_100 : (5014949 / 1000000 : ℝ) ≤ log2 ((1 - (3 / 100 : ℝ)) / (3 / 100 : ℝ)) ∧ log2 ((1 - (3 / 100 : ℝ)) / (3 / 100 : ℝ)) ≤ (5014951 / 1000000 : ℝ) :=
  log2_ratio_bounds_of_log (q := (3 / 100 : ℝ)) (log_bounds_dyadic_pos (r := (1 - (3 / 100 : ℝ)) / (3 / 100 : ℝ)) (u := (1 / 193 : ℝ)) (lo := (1738049 / 500000 : ℝ)) (hi := (3476099 / 1000000 : ℝ)) (5 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hpb_347_10000 : (4797969 / 1000000 : ℝ) ≤ log2 ((1 - (347 / 10000 : ℝ)) / (347 / 10000 : ℝ)) ∧ log2 ((1 - (347 / 10000 : ℝ)) / (347 / 10000 : ℝ)) ≤ (4797971 / 1000000 : ℝ) :=
  log2_ratio_bounds_of_log (q := (347 / 10000 : ℝ)) (log_bounds_dyadic_neg (r := (1 - (347 / 10000 : ℝ)) / (347 / 10000 : ℝ)) (u := (1451 / 20757 : ℝ)) (lo := (3325699 / 1000000 : ℝ)) (hi := (33257 / 10000 : ℝ)) (5 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hpb_61_1250 : (856959 / 200000 : ℝ) ≤ log2 ((1 - (61 / 1250 : ℝ)) / (61 / 1250 : ℝ)) ∧ log2 ((1 - (61 / 1250 : ℝ)) / (61 / 1250 : ℝ)) ≤ (2142399 / 500000 : ℝ) :=
  log2_ratio_bounds_of_log (q := (61 / 1250 : ℝ)) (log_bounds_dyadic_pos (r := (1 - (61 / 1250 : ℝ)) / (61 / 1250 : ℝ)) (u := (213 / 2165 : ℝ)) (lo := (1484997 / 500000 : ℝ)) (hi := (593999 / 200000 : ℝ)) (4 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hpb_817_10000 : (698111 / 200000 : ℝ) ≤ log2 ((1 - (817 / 10000 : ℝ)) / (817 / 10000 : ℝ)) ∧ log2 ((1 - (817 / 10000 : ℝ)) / (817 / 10000 : ℝ)) ≤ (3490559 / 1000000 : ℝ) :=
  log2_ratio_bounds_of_log (q := (817 / 10000 : ℝ)) (log_bounds_dyadic_pos (r := (1 - (817 / 10000 : ℝ)) / (817 / 10000 : ℝ)) (u := (2647 / 15719 : ℝ)) (lo := (2419469 / 1000000 : ℝ)) (hi := (2419471 / 1000000 : ℝ)) (3 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hpb_911_10000 : (1659299 / 500000 : ℝ) ≤ log2 ((1 - (911 / 10000 : ℝ)) / (911 / 10000 : ℝ)) ∧ log2 ((1 - (911 / 10000 : ℝ)) / (911 / 10000 : ℝ)) ≤ (16593 / 5000 : ℝ) :=
  log2_ratio_bounds_of_log (q := (911 / 10000 : ℝ)) (log_bounds_dyadic_pos (r := (1 - (911 / 10000 : ℝ)) / (911 / 10000 : ℝ)) (u := (1801 / 16377 : ℝ)) (lo := (2300277 / 1000000 : ℝ)) (hi := (1150139 / 500000 : ℝ)) (3 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hpb_263_2500 : (3088429 / 1000000 : ℝ) ≤ log2 ((1 - (263 / 2500 : ℝ)) / (263 / 2500 : ℝ)) ∧ log2 ((1 - (263 / 2500 : ℝ)) / (263 / 2500 : ℝ)) ≤ (3088431 / 1000000 : ℝ) :=
  log2_ratio_bounds_of_log (q := (263 / 2500 : ℝ)) (log_bounds_dyadic_pos (r := (1 - (263 / 2500 : ℝ)) / (263 / 2500 : ℝ)) (u := (133 / 4341 : ℝ)) (lo := (33449 / 15625 : ℝ)) (hi := (2140737 / 1000000 : ℝ)) (3 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hpb_31_250 : (2820589 / 1000000 : ℝ) ≤ log2 ((1 - (31 / 250 : ℝ)) / (31 / 250 : ℝ)) ∧ log2 ((1 - (31 / 250 : ℝ)) / (31 / 250 : ℝ)) ≤ (176287 / 62500 : ℝ) :=
  log2_ratio_bounds_of_log (q := (31 / 250 : ℝ)) (log_bounds_dyadic_neg (r := (1 - (31 / 250 : ℝ)) / (31 / 250 : ℝ)) (u := (29 / 467 : ℝ)) (lo := (488771 / 250000 : ℝ)) (hi := (391017 / 200000 : ℝ)) (3 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hpb_1261_10000 : (1396449 / 500000 : ℝ) ≤ log2 ((1 - (1261 / 10000 : ℝ)) / (1261 / 10000 : ℝ)) ∧ log2 ((1 - (1261 / 10000 : ℝ)) / (1261 / 10000 : ℝ)) ≤ (2792901 / 1000000 : ℝ) :=
  log2_ratio_bounds_of_log (q := (1261 / 10000 : ℝ)) (log_bounds_dyadic_neg (r := (1 - (1261 / 10000 : ℝ)) / (1261 / 10000 : ℝ)) (u := (1349 / 18827 : ℝ)) (lo := (193589 / 100000 : ℝ)) (hi := (1935891 / 1000000 : ℝ)) (3 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hpb_13_100 : (1371251 / 500000 : ℝ) ≤ log2 ((1 - (13 / 100 : ℝ)) / (13 / 100 : ℝ)) ∧ log2 ((1 - (13 / 100 : ℝ)) / (13 / 100 : ℝ)) ≤ (548501 / 200000 : ℝ) :=
  log2_ratio_bounds_of_log (q := (13 / 100 : ℝ)) (log_bounds_dyadic_neg (r := (1 - (13 / 100 : ℝ)) / (13 / 100 : ℝ)) (u := (17 / 191 : ℝ)) (lo := (950479 / 500000 : ℝ)) (hi := (1900959 / 1000000 : ℝ)) (3 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hpb_1337_10000 : (1347933 / 500000 : ℝ) ≤ log2 ((1 - (1337 / 10000 : ℝ)) / (1337 / 10000 : ℝ)) ∧ log2 ((1 - (1337 / 10000 : ℝ)) / (1337 / 10000 : ℝ)) ≤ (673967 / 250000 : ℝ) :=
  log2_ratio_bounds_of_log (q := (1337 / 10000 : ℝ)) (log_bounds_dyadic_neg (r := (1 - (1337 / 10000 : ℝ)) / (1337 / 10000 : ℝ)) (u := (2033 / 19359 : ℝ)) (lo := (233579 / 125000 : ℝ)) (hi := (1868633 / 1000000 : ℝ)) (3 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hpb_357_2500 : (517127 / 200000 : ℝ) ≤ log2 ((1 - (357 / 2500 : ℝ)) / (357 / 2500 : ℝ)) ∧ log2 ((1 - (357 / 2500 : ℝ)) / (357 / 2500 : ℝ)) ≤ (1292819 / 500000 : ℝ) :=
  log2_ratio_bounds_of_log (q := (357 / 2500 : ℝ)) (log_bounds_dyadic_neg (r := (1 - (357 / 2500 : ℝ)) / (357 / 2500 : ℝ)) (u := (713 / 4999 : ℝ)) (lo := (896113 / 500000 : ℝ)) (hi := (1792227 / 1000000 : ℝ)) (3 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hpb_2859_20000 : (645967 / 250000 : ℝ) ≤ log2 ((1 - (2859 / 20000 : ℝ)) / (2859 / 20000 : ℝ)) ∧ log2 ((1 - (2859 / 20000 : ℝ)) / (2859 / 20000 : ℝ)) ≤ (258387 / 100000 : ℝ) :=
  log2_ratio_bounds_of_log (q := (2859 / 20000 : ℝ)) (log_bounds_dyadic_neg (r := (1 - (2859 / 20000 : ℝ)) / (2859 / 20000 : ℝ)) (u := (5731 / 40013 : ℝ)) (lo := (1791001 / 1000000 : ℝ)) (hi := (895501 / 500000 : ℝ)) (3 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hpb_761_5000 : (2477753 / 1000000 : ℝ) ≤ log2 ((1 - (761 / 5000 : ℝ)) / (761 / 5000 : ℝ)) ∧ log2 ((1 - (761 / 5000 : ℝ)) / (761 / 5000 : ℝ)) ≤ (2477757 / 1000000 : ℝ) :=
  log2_ratio_bounds_of_log (q := (761 / 5000 : ℝ)) (log_bounds_dyadic_pos (r := (1 - (761 / 5000 : ℝ)) / (761 / 5000 : ℝ)) (u := (1195 / 7283 : ℝ)) (lo := (214681 / 125000 : ℝ)) (hi := (34349 / 20000 : ℝ)) (2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hpb_3229_20000 : (297101 / 125000 : ℝ) ≤ log2 ((1 - (3229 / 20000 : ℝ)) / (3229 / 20000 : ℝ)) ∧ log2 ((1 - (3229 / 20000 : ℝ)) / (3229 / 20000 : ℝ)) ≤ (237681 / 100000 : ℝ) :=
  log2_ratio_bounds_of_log (q := (3229 / 20000 : ℝ)) (log_bounds_dyadic_pos (r := (1 - (3229 / 20000 : ℝ)) / (3229 / 20000 : ℝ)) (u := (3855 / 29687 : ℝ)) (lo := (823739 / 500000 : ℝ)) (hi := (1647479 / 1000000 : ℝ)) (2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hpb_171_1000 : (1138687 / 500000 : ℝ) ≤ log2 ((1 - (171 / 1000 : ℝ)) / (171 / 1000 : ℝ)) ∧ log2 ((1 - (171 / 1000 : ℝ)) / (171 / 1000 : ℝ)) ≤ (2277377 / 1000000 : ℝ) :=
  log2_ratio_bounds_of_log (q := (171 / 1000 : ℝ)) (log_bounds_dyadic_pos (r := (1 - (171 / 1000 : ℝ)) / (171 / 1000 : ℝ)) (u := (145 / 1513 : ℝ)) (lo := (394639 / 250000 : ℝ)) (hi := (1578557 / 1000000 : ℝ)) (2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hpb_1781_10000 : (1103137 / 500000 : ℝ) ≤ log2 ((1 - (1781 / 10000 : ℝ)) / (1781 / 10000 : ℝ)) ∧ log2 ((1 - (1781 / 10000 : ℝ)) / (1781 / 10000 : ℝ)) ≤ (2206277 / 1000000 : ℝ) :=
  log2_ratio_bounds_of_log (q := (1781 / 10000 : ℝ)) (log_bounds_dyadic_pos (r := (1 - (1781 / 10000 : ℝ)) / (1781 / 10000 : ℝ)) (u := (1095 / 15343 : ℝ)) (lo := (1529273 / 1000000 : ℝ)) (hi := (764637 / 500000 : ℝ)) (2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hpb_389_2000 : (1025057 / 500000 : ℝ) ≤ log2 ((1 - (389 / 2000 : ℝ)) / (389 / 2000 : ℝ)) ∧ log2 ((1 - (389 / 2000 : ℝ)) / (389 / 2000 : ℝ)) ≤ (512529 / 250000 : ℝ) :=
  log2_ratio_bounds_of_log (q := (389 / 2000 : ℝ)) (log_bounds_dyadic_pos (r := (1 - (389 / 2000 : ℝ)) / (389 / 2000 : ℝ)) (u := (55 / 3167 : ℝ)) (lo := (1421031 / 1000000 : ℝ)) (hi := (177629 / 125000 : ℝ)) (2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hpb_51_250 : (1964199 / 1000000 : ℝ) ≤ log2 ((1 - (51 / 250 : ℝ)) / (51 / 250 : ℝ)) ∧ log2 ((1 - (51 / 250 : ℝ)) / (51 / 250 : ℝ)) ≤ (1964201 / 1000000 : ℝ) :=
  log2_ratio_bounds_of_log (q := (51 / 250 : ℝ)) (log_bounds_dyadic_neg (r := (1 - (51 / 250 : ℝ)) / (51 / 250 : ℝ)) (u := (5 / 403 : ℝ)) (lo := (1361479 / 1000000 : ℝ)) (hi := (34037 / 25000 : ℝ)) (2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hpb_1043_5000 : (961833 / 500000 : ℝ) ≤ log2 ((1 - (1043 / 5000 : ℝ)) / (1043 / 5000 : ℝ)) ∧ log2 ((1 - (1043 / 5000 : ℝ)) / (1043 / 5000 : ℝ)) ≤ (480917 / 250000 : ℝ) :=
  log2_ratio_bounds_of_log (q := (1043 / 5000 : ℝ)) (log_bounds_dyadic_neg (r := (1 - (1043 / 5000 : ℝ)) / (1043 / 5000 : ℝ)) (u := (215 / 8129 : ℝ)) (lo := (166673 / 125000 : ℝ)) (hi := (266677 / 200000 : ℝ)) (2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hpb_2373_10000 : (842201 / 500000 : ℝ) ≤ log2 ((1 - (2373 / 10000 : ℝ)) / (2373 / 10000 : ℝ)) ∧ log2 ((1 - (2373 / 10000 : ℝ)) / (2373 / 10000 : ℝ)) ≤ (336881 / 200000 : ℝ) :=
  log2_ratio_bounds_of_log (q := (2373 / 10000 : ℝ)) (log_bounds_dyadic_neg (r := (1 - (2373 / 10000 : ℝ)) / (2373 / 10000 : ℝ)) (u := (1865 / 17119 : ℝ)) (lo := (1167539 / 1000000 : ℝ)) (hi := (58377 / 50000 : ℝ)) (2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hpb_1231_5000 : (1614349 / 1000000 : ℝ) ≤ log2 ((1 - (1231 / 5000 : ℝ)) / (1231 / 5000 : ℝ)) ∧ log2 ((1 - (1231 / 5000 : ℝ)) / (1231 / 5000 : ℝ)) ≤ (1614353 / 1000000 : ℝ) :=
  log2_ratio_bounds_of_log (q := (1231 / 5000 : ℝ)) (log_bounds_dyadic_neg (r := (1 - (1231 / 5000 : ℝ)) / (1231 / 5000 : ℝ)) (u := (1155 / 8693 : ℝ)) (lo := (559491 / 500000 : ℝ)) (hi := (139873 / 125000 : ℝ)) (2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hpb_139_500 : (86057 / 62500 : ℝ) ≤ log2 ((1 - (139 / 500 : ℝ)) / (139 / 500 : ℝ)) ∧ log2 ((1 - (139 / 500 : ℝ)) / (139 / 500 : ℝ)) ≤ (344229 / 250000 : ℝ) :=
  log2_ratio_bounds_of_log (q := (139 / 500 : ℝ)) (log_bounds_dyadic_pos (r := (1 - (139 / 500 : ℝ)) / (139 / 500 : ℝ)) (u := (83 / 639 : ℝ)) (lo := (954403 / 1000000 : ℝ)) (hi := (190881 / 200000 : ℝ)) (1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hpb_39_125 : (1140861 / 1000000 : ℝ) ≤ log2 ((1 - (39 / 125 : ℝ)) / (39 / 125 : ℝ)) ∧ log2 ((1 - (39 / 125 : ℝ)) / (39 / 125 : ℝ)) ≤ (17826 / 15625 : ℝ) :=
  log2_ratio_bounds_of_log (q := (39 / 125 : ℝ)) (log_bounds_dyadic_pos (r := (1 - (39 / 125 : ℝ)) / (39 / 125 : ℝ)) (u := (2 / 41 : ℝ)) (lo := (158157 / 200000 : ℝ)) (hi := (395393 / 500000 : ℝ)) (1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hpb_3261_10000 : (1047219 / 1000000 : ℝ) ≤ log2 ((1 - (3261 / 10000 : ℝ)) / (3261 / 10000 : ℝ)) ∧ log2 ((1 - (3261 / 10000 : ℝ)) / (3261 / 10000 : ℝ)) ≤ (1047221 / 1000000 : ℝ) :=
  log2_ratio_bounds_of_log (q := (3261 / 10000 : ℝ)) (log_bounds_dyadic_pos (r := (1 - (3261 / 10000 : ℝ)) / (3261 / 10000 : ℝ)) (u := (217 / 13261 : ℝ)) (lo := (725877 / 1000000 : ℝ)) (hi := (362939 / 500000 : ℝ)) (1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hpb_3779_10000 : (719141 / 1000000 : ℝ) ≤ log2 ((1 - (3779 / 10000 : ℝ)) / (3779 / 10000 : ℝ)) ∧ log2 ((1 - (3779 / 10000 : ℝ)) / (3779 / 10000 : ℝ)) ≤ (89893 / 125000 : ℝ) :=
  log2_ratio_bounds_of_log (q := (3779 / 10000 : ℝ)) (log_bounds_dyadic_neg (r := (1 - (3779 / 10000 : ℝ)) / (3779 / 10000 : ℝ)) (u := (1337 / 13779 : ℝ)) (lo := (498471 / 1000000 : ℝ)) (hi := (62309 / 125000 : ℝ)) (1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hpb_153_400 : (345489 / 500000 : ℝ) ≤ log2 ((1 - (153 / 400 : ℝ)) / (153 / 400 : ℝ)) ∧ log2 ((1 - (153 / 400 : ℝ)) / (153 / 400 : ℝ)) ≤ (690981 / 1000000 : ℝ) :=
  log2_ratio_bounds_of_log (q := (153 / 400 : ℝ)) (log_bounds_dyadic_neg (r := (1 - (153 / 400 : ℝ)) / (153 / 400 : ℝ)) (u := (59 / 553 : ℝ)) (lo := (9579 / 20000 : ℝ)) (hi := (478951 / 1000000 : ℝ)) (1 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hpb_859_2000 : (12799 / 31250 : ℝ) ≤ log2 ((1 - (859 / 2000 : ℝ)) / (859 / 2000 : ℝ)) ∧ log2 ((1 - (859 / 2000 : ℝ)) / (859 / 2000 : ℝ)) ≤ (40957 / 100000 : ℝ) :=
  log2_ratio_bounds_of_log (q := (859 / 2000 : ℝ)) (log_bounds_dyadic_pos (r := (1 - (859 / 2000 : ℝ)) / (859 / 2000 : ℝ)) (u := (141 / 1000 : ℝ)) (lo := (283891 / 1000000 : ℝ)) (hi := (70973 / 250000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hpb_4297_10000 : (408389 / 1000000 : ℝ) ≤ log2 ((1 - (4297 / 10000 : ℝ)) / (4297 / 10000 : ℝ)) ∧ log2 ((1 - (4297 / 10000 : ℝ)) / (4297 / 10000 : ℝ)) ≤ (408393 / 1000000 : ℝ) :=
  log2_ratio_bounds_of_log (q := (4297 / 10000 : ℝ)) (log_bounds_dyadic_pos (r := (1 - (4297 / 10000 : ℝ)) / (4297 / 10000 : ℝ)) (u := (703 / 5000 : ℝ)) (lo := (141537 / 500000 : ℝ)) (hi := (70769 / 250000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hpb_2389_5000 : (64097 / 500000 : ℝ) ≤ log2 ((1 - (2389 / 5000 : ℝ)) / (2389 / 5000 : ℝ)) ∧ log2 ((1 - (2389 / 5000 : ℝ)) / (2389 / 5000 : ℝ)) ≤ (128197 / 1000000 : ℝ) :=
  log2_ratio_bounds_of_log (q := (2389 / 5000 : ℝ)) (log_bounds_dyadic_pos (r := (1 - (2389 / 5000 : ℝ)) / (2389 / 5000 : ℝ)) (u := (111 / 2500 : ℝ)) (lo := (44429 / 500000 : ℝ)) (hi := (88859 / 1000000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


/-! ### 2. Channel Parameters, Capacities, `c₀`, `η₁`, `q₂`-Coefficients, and Coset Gap -/

lemma hd1_bounds : (194391 / 1000000 : ℝ) ≤ binaryEntropy δ₁ ∧ binaryEntropy δ₁ ≤ (194393 / 1000000 : ℝ) := by
  unfold δ₁; exact hb_3_100

lemma hd2_bounds : (557437 / 1000000 : ℝ) ≤ binaryEntropy δ₂ ∧ binaryEntropy δ₂ ≤ (1742 / 3125 : ℝ) := by
  unfold δ₂; exact hb_13_100

lemma C1_bounds : (805607 / 1000000 : ℝ) ≤ C₁ ∧ C₁ ≤ (805609 / 1000000 : ℝ) := by
  unfold C₁; constructor <;> linarith [hd1_bounds.1, hd1_bounds.2]

lemma C2_bounds : (1383 / 3125 : ℝ) ≤ C₂ ∧ C₂ ≤ (442563 / 1000000 : ℝ) := by
  unfold C₂; constructor <;> linarith [hd2_bounds.1, hd2_bounds.2]

private lemma div_le_C1_pos {a ahi : ℝ} (h : a ≤ ahi) (ha : 0 ≤ ahi) :
    a / C₁ ≤ ahi / (805607 / 1000000) := by
  have h0 := div_le_of_bounds (b := C₁) (blo := 805607 / 1000000) (bhi := 805609 / 1000000)
    (by norm_num) C1_bounds.1 C1_bounds.2 h
  simpa [ha] using h0

private lemma div_ge_C2_pos {a alo : ℝ} (h : alo ≤ a) (ha : 0 ≤ alo) :
    alo / (442563 / 1000000) ≤ a / C₂ :=
  div_ge_of_bounds (b := C₂) (blo := 1383 / 3125) (bhi := 442563 / 1000000)
    (by norm_num) C2_bounds.1 C2_bounds.2 h ha

private lemma div_le_2C2_pos {a ahi : ℝ} (h : a ≤ ahi) (ha : 0 ≤ ahi) :
    a / (2 * C₂) ≤ ahi / (2 * (1383 / 3125)) := by
  have h0 := div_le_of_bounds (b := 2 * C₂) (blo := 2 * (1383 / 3125)) (bhi := 2 * (442563 / 1000000))
    (by norm_num) (by linarith [C2_bounds.1]) (by linarith [C2_bounds.2]) h
  simpa [ha] using h0

private lemma div_ge_2C2_pos {a alo : ℝ} (h : alo ≤ a) (ha : 0 ≤ alo) :
    alo / (2 * (442563 / 1000000)) ≤ a / (2 * C₂) :=
  div_ge_of_bounds (b := 2 * C₂) (blo := 2 * (1383 / 3125)) (bhi := 2 * (442563 / 1000000))
    (by norm_num) (by linarith [C2_bounds.1]) (by linarith [C2_bounds.2]) h ha

theorem C1_pos : 0 < C₁ := by linarith [C1_bounds.1]
theorem C2_pos : 0 < C₂ := by linarith [C2_bounds.1]
theorem C2_lt_C1 : C₂ < C₁ := by linarith [C1_bounds.1, C2_bounds.2]
theorem C1_lt_two_C2 : C₁ < 2 * C₂ := by linarith [C1_bounds.2, C2_bounds.1]

theorem tau_star_d1_lt_d2 : binaryConv τ δ₁ < δ₂ := by
  unfold binaryConv τ δ₁ δ₂; norm_num

theorem d2_lt_tau_star_d2 : δ₂ < binaryConv τ δ₂ := by
  unfold binaryConv τ δ₂; norm_num

theorem c0_nonneg : 0 ≤ c₀ := by
  unfold c₀ L₁
  have ht := hb_1261_10000
  have hl := hpb_1261_10000
  have hd := hd1_bounds
  unfold t₀ at *
  linarith

theorem mgl_ratio_le : (1 - 2 * δ₂) ^ 2 / C₂ ≤ 1 / C₁ := by
  have h1 := div_le_of_bounds (a := (1 - 2 * δ₂) ^ 2) (b := C₂) (ahi := (1 - 2 * (13 / 100 : ℝ)) ^ 2)
    (blo := (1383 / 3125 : ℝ)) (bhi := (442563 / 1000000 : ℝ)) (by norm_num) C2_bounds.1 C2_bounds.2 (by unfold δ₂; norm_num)
  have h2 := div_ge_of_bounds (a := 1) (b := C₁) (alo := 1) (blo := (805607 / 1000000 : ℝ)) (bhi := (805609 / 1000000 : ℝ))
    (by norm_num) C1_bounds.1 C1_bounds.2 le_rfl zero_le_one
  norm_num at h1 h2
  rw [one_div]
  linarith

theorem c0_div_C1_le_eta1 : c₀ / C₁ ≤ η₁ := by
  have hc0_hi : c₀ ≤ (352811 / 5000000000 : ℝ) := by
    unfold c₀ L₁
    have ht := hb_1261_10000
    have hl := hpb_1261_10000
    have hd := hd1_bounds
    unfold t₀ at *
    linarith
  have h1 := div_le_of_bounds (a := c₀) (b := C₁) (ahi := (352811 / 5000000000 : ℝ))
    (blo := (805607 / 1000000 : ℝ)) (bhi := (805609 / 1000000 : ℝ)) (by norm_num) C1_bounds.1 C1_bounds.2 hc0_hi
  unfold η₁
  norm_num at h1
  linarith

theorem psiHat_dirty_paper_cert {p r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    binaryEntropy (min (1 / 2) (p + r)) - binaryEntropy (binaryConv p δ₁) ≤ psiHat r :=
  psiHat_dirty_paper c0_nonneg hp0 hp1 hr0 hr1

theorem psiHat_eta1_cert {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    psiHat t / C₁ + (1 - binaryEntropy (binaryConv t δ₂)) / C₂ - 1 ≤ η₁ :=
  psiHat_eta1_bound C1_pos C2_pos mgl_ratio_le c0_div_C1_le_eta1 ht0 ht1

theorem q2_coeff_B1_le : L₁ / C₁ + L₂ / (2 * C₂) ≤ 2 * M_wt := by
  have hL1 : L₁ ≤ (2792901 / 1000000 : ℝ) := by unfold L₁ t₀; exact hpb_1261_10000.2
  have hL2 : L₂ ≤ (1 - 2 * (13 / 100 : ℝ)) * (548501 / 200000 : ℝ) := by
    unfold L₂ δ₂
    have h := hpb_13_100.2
    linarith
  have h1 := div_le_of_bounds (a := L₁) (b := C₁) (ahi := (2792901 / 1000000 : ℝ))
    (blo := (805607 / 1000000 : ℝ)) (bhi := (805609 / 1000000 : ℝ)) (by norm_num) C1_bounds.1 C1_bounds.2 hL1
  have h2 := div_le_of_bounds (a := L₂) (b := 2 * C₂) (ahi := (1 - 2 * (13 / 100 : ℝ)) * (548501 / 200000 : ℝ))
    (blo := 2 * (1383 / 3125 : ℝ)) (bhi := 2 * (442563 / 1000000 : ℝ)) (by norm_num)
    (by linarith [C2_bounds.1]) (by linarith [C2_bounds.2]) hL2
  unfold M_wt
  norm_num at h1 h2
  linarith

theorem q2_coeff_B2_le : (1 / C₁ + 1 / (2 * C₂)) * L₁'' + L₂ / (2 * C₂) ≤ 2 * M_wt := by
  have hL1pp_nn : 0 ≤ L₁'' := by
    unfold L₁'' δ₁
    have h := hpb_3_100.1
    linarith
  have hL1pp : L₁'' ≤ (1 - 2 * (3 / 100 : ℝ)) * (5014951 / 1000000 : ℝ) := by
    unfold L₁'' δ₁
    have h := hpb_3_100.2
    linarith
  have hL2 : L₂ ≤ (1 - 2 * (13 / 100 : ℝ)) * (548501 / 200000 : ℝ) := by
    unfold L₂ δ₂
    have h := hpb_13_100.2
    linarith
  have h1 := div_le_of_bounds (a := 1) (b := C₁) (ahi := 1) (blo := (805607 / 1000000 : ℝ)) (bhi := (805609 / 1000000 : ℝ))
    (by norm_num) C1_bounds.1 C1_bounds.2 le_rfl
  have h2 := div_le_of_bounds (a := 1) (b := 2 * C₂) (ahi := 1) (blo := 2 * (1383 / 3125 : ℝ)) (bhi := 2 * (442563 / 1000000 : ℝ))
    (by norm_num) (by linarith [C2_bounds.1]) (by linarith [C2_bounds.2]) le_rfl
  have h3 := div_le_of_bounds (a := L₂) (b := 2 * C₂) (ahi := (1 - 2 * (13 / 100 : ℝ)) * (548501 / 200000 : ℝ))
    (blo := 2 * (1383 / 3125 : ℝ)) (bhi := 2 * (442563 / 1000000 : ℝ)) (by norm_num)
    (by linarith [C2_bounds.1]) (by linarith [C2_bounds.2]) hL2
  unfold M_wt
  norm_num at h1 h2 h3
  have h1' : 1 / C₁ ≤ 1000000 / 805607 := by rw [one_div]; exact h1
  have h2' : 1 / (2 * C₂) ≤ 3125 / 2766 := by
    have : 1 / (2 * C₂) = C₂⁻¹ * (1 / 2) := by ring
    linarith
  nlinarith

theorem coset_strict_gap : (M_wt - 1) + 2035 / 1000 < sepFun (R₁star, R₂star, R₃star) := by
  have hR1 : (346357 / 1000000 : ℝ) ≤ R₁star := by
    unfold R₁star
    have hts : binaryConv τ δ₁ = (31 / 250 : ℝ) := by unfold binaryConv τ δ₁; norm_num
    rw [hts]
    linarith [hb_31_250.1, hd1_bounds.2]
  have hR3 : (135071 / 500000 : ℝ) ≤ R₃star := by
    unfold R₃star
    have hts : binaryConv τ δ₂ = (51 / 250 : ℝ) := by unfold binaryConv τ δ₂; norm_num
    rw [hts]
    linarith [hb_51_250.2]
  have hq1 := div_ge_of_bounds (a := R₁star) (b := C₁) (alo := (346357 / 1000000 : ℝ))
    (blo := (805607 / 1000000 : ℝ)) (bhi := (805609 / 1000000 : ℝ)) (by norm_num) C1_bounds.1 C1_bounds.2 hR1 (by norm_num)
  have hq3 := div_ge_of_bounds (a := R₃star) (b := C₂) (alo := (135071 / 500000 : ℝ))
    (blo := (1383 / 3125 : ℝ)) (bhi := (442563 / 1000000 : ℝ)) (by norm_num) C2_bounds.1 C2_bounds.2 hR3 (by norm_num)
  have hq2 : R₂star / C₂ = 1 := div_self C2_pos.ne'
  unfold sepFun M_wt
  rw [hq2]
  norm_num at hq1 hq3
  linarith


/-! ### 3. Global Linear Envelopes on `fFun` over `[0, 1/2]` -/

private lemma fFun_line0_0 {t : ℝ} (ht0 : (0 : ℝ) ≤ t) (ht1 : t ≤ (1 / 25 : ℝ)) :
    fFun t ≤ (-609 / 500 : ℝ) + (0 : ℝ) * binaryEntropy t := by
  refine fFun_le_on_interval C1_pos C2_pos (t0 := (0 : ℝ)) (t1 := (1 / 25 : ℝ)) (ak := (-609 / 500 : ℝ)) (bk := (0 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ht0 ht1
  · have hm : binaryConv (((0 : ℝ) + (1 / 25 : ℝ)) / 2) δ₁ = (61 / 1250 : ℝ) := by unfold binaryConv δ₁; norm_num
    have ha2 : binaryConv (0 : ℝ) δ₂ = (13 / 100 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hm, ha2]
    have hhm := hb_61_1250
    have hsm := hpb_61_1250
    have hha2 := hb_13_100
    have hnum : binaryEntropy (61 / 1250 : ℝ) + (1 - 2 * δ₁) * log2 ((1 - (61 / 1250 : ℝ)) / (61 / 1250 : ℝ)) * ((0 : ℝ) - ((0 : ℝ) + (1 / 25 : ℝ)) / 2) - binaryEntropy δ₁ ≤ (3166427 / 500000000 : ℝ) := by
      have hd := hd1_bounds.1
      unfold δ₁ at *
      nlinarith [hhm.2, hsm.1]
    have hq1 := div_le_C1_pos hnum (by norm_num)
    have hq2 := div_ge_C2_pos hha2.1 (by norm_num)
    linarith
  · have hm : binaryConv (((0 : ℝ) + (1 / 25 : ℝ)) / 2) δ₁ = (61 / 1250 : ℝ) := by unfold binaryConv δ₁; norm_num
    have hb2 : binaryConv (1 / 25 : ℝ) δ₂ = (399 / 2500 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hm, hb2]
    have hhm := hb_61_1250
    have hsm := hpb_61_1250
    have hhb2 := hb_399_2500
    have hnum : binaryEntropy (61 / 1250 : ℝ) + (1 - 2 * δ₁) * log2 ((1 - (61 / 1250 : ℝ)) / (61 / 1250 : ℝ)) * ((1 / 25 : ℝ) - ((0 : ℝ) + (1 / 25 : ℝ)) / 2) - binaryEntropy δ₁ ≤ (209301503 / 1250000000 : ℝ) := by
      have hd := hd1_bounds.1
      unfold δ₁ at *
      nlinarith [hhm.2, hsm.2]
    have hq1 := div_le_C1_pos hnum (by norm_num)
    have hq2 := div_ge_C2_pos hhb2.1 (by norm_num)
    linarith

private lemma fFun_line0_1 {t : ℝ} (ht0 : (1 / 25 : ℝ) ≤ t) (ht1 : t ≤ (7 / 100 : ℝ)) :
    fFun t ≤ (-609 / 500 : ℝ) + (0 : ℝ) * binaryEntropy t := by
  refine fFun_le_on_interval C1_pos C2_pos (t0 := (1 / 25 : ℝ)) (t1 := (7 / 100 : ℝ)) (ak := (-609 / 500 : ℝ)) (bk := (0 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ht0 ht1
  · have hm : binaryConv (((1 / 25 : ℝ) + (7 / 100 : ℝ)) / 2) δ₁ = (817 / 10000 : ℝ) := by unfold binaryConv δ₁; norm_num
    have ha2 : binaryConv (1 / 25 : ℝ) δ₂ = (399 / 2500 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hm, ha2]
    have hhm := hb_817_10000
    have hsm := hpb_817_10000
    have hha2 := hb_399_2500
    have hnum : binaryEntropy (817 / 10000 : ℝ) + (1 - 2 * δ₁) * log2 ((1 - (817 / 10000 : ℝ)) / (817 / 10000 : ℝ)) * ((1 / 25 : ℝ) - ((1 / 25 : ℝ) + (7 / 100 : ℝ)) / 2) - binaryEntropy δ₁ ≤ (329070349 / 2000000000 : ℝ) := by
      have hd := hd1_bounds.1
      unfold δ₁ at *
      nlinarith [hhm.2, hsm.1]
    have hq1 := div_le_C1_pos hnum (by norm_num)
    have hq2 := div_ge_C2_pos hha2.1 (by norm_num)
    linarith
  · have hm : binaryConv (((1 / 25 : ℝ) + (7 / 100 : ℝ)) / 2) δ₁ = (817 / 10000 : ℝ) := by unfold binaryConv δ₁; norm_num
    have hb2 : binaryConv (7 / 100 : ℝ) δ₂ = (909 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hm, hb2]
    have hhm := hb_817_10000
    have hsm := hpb_817_10000
    have hhb2 := hb_909_5000
    have hnum : binaryEntropy (817 / 10000 : ℝ) + (1 - 2 * δ₁) * log2 ((1 - (817 / 10000 : ℝ)) / (817 / 10000 : ℝ)) * ((7 / 100 : ℝ) - ((1 / 25 : ℝ) + (7 / 100 : ℝ)) / 2) - binaryEntropy δ₁ ≤ (2629688819 / 10000000000 : ℝ) := by
      have hd := hd1_bounds.1
      unfold δ₁ at *
      nlinarith [hhm.2, hsm.2]
    have hq1 := div_le_C1_pos hnum (by norm_num)
    have hq2 := div_ge_C2_pos hhb2.1 (by norm_num)
    linarith

private lemma fFun_line0_2 {t : ℝ} (ht0 : (7 / 100 : ℝ) ≤ t) (ht1 : t ≤ (9 / 100 : ℝ)) :
    fFun t ≤ (-609 / 500 : ℝ) + (0 : ℝ) * binaryEntropy t := by
  refine fFun_le_on_interval C1_pos C2_pos (t0 := (7 / 100 : ℝ)) (t1 := (9 / 100 : ℝ)) (ak := (-609 / 500 : ℝ)) (bk := (0 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ht0 ht1
  · have hm : binaryConv (((7 / 100 : ℝ) + (9 / 100 : ℝ)) / 2) δ₁ = (263 / 2500 : ℝ) := by unfold binaryConv δ₁; norm_num
    have ha2 : binaryConv (7 / 100 : ℝ) δ₂ = (909 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hm, ha2]
    have hhm := hb_263_2500
    have hsm := hpb_263_2500
    have hha2 := hb_909_5000
    have hnum : binaryEntropy (263 / 2500 : ℝ) + (1 - 2 * δ₁) * log2 ((1 - (263 / 2500 : ℝ)) / (263 / 2500 : ℝ)) * ((7 / 100 : ℝ) - ((7 / 100 : ℝ) + (9 / 100 : ℝ)) / 2) - binaryEntropy δ₁ ≤ (1309223837 / 5000000000 : ℝ) := by
      have hd := hd1_bounds.1
      unfold δ₁ at *
      nlinarith [hhm.2, hsm.1]
    have hq1 := div_le_C1_pos hnum (by norm_num)
    have hq2 := div_ge_C2_pos hha2.1 (by norm_num)
    linarith
  · have hm : binaryConv (((7 / 100 : ℝ) + (9 / 100 : ℝ)) / 2) δ₁ = (263 / 2500 : ℝ) := by unfold binaryConv δ₁; norm_num
    have hb2 : binaryConv (9 / 100 : ℝ) δ₂ = (983 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hm, hb2]
    have hhm := hb_263_2500
    have hsm := hpb_263_2500
    have hhb2 := hb_983_5000
    have hnum : binaryEntropy (263 / 2500 : ℝ) + (1 - 2 * δ₁) * log2 ((1 - (263 / 2500 : ℝ)) / (263 / 2500 : ℝ)) * ((9 / 100 : ℝ) - ((7 / 100 : ℝ) + (9 / 100 : ℝ)) / 2) - binaryEntropy δ₁ ≤ (1599536257 / 5000000000 : ℝ) := by
      have hd := hd1_bounds.1
      unfold δ₁ at *
      nlinarith [hhm.2, hsm.2]
    have hq1 := div_le_C1_pos hnum (by norm_num)
    have hq2 := div_ge_C2_pos hhb2.1 (by norm_num)
    linarith

private lemma fFun_line0_3 {t : ℝ} (ht0 : (9 / 100 : ℝ) ≤ t) (ht1 : t ≤ (11 / 100 : ℝ)) :
    fFun t ≤ (-609 / 500 : ℝ) + (0 : ℝ) * binaryEntropy t := by
  refine fFun_le_on_interval C1_pos C2_pos (t0 := (9 / 100 : ℝ)) (t1 := (11 / 100 : ℝ)) (ak := (-609 / 500 : ℝ)) (bk := (0 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ht0 ht1
  · have hm : binaryConv (((9 / 100 : ℝ) + (11 / 100 : ℝ)) / 2) δ₁ = (31 / 250 : ℝ) := by unfold binaryConv δ₁; norm_num
    have ha2 : binaryConv (9 / 100 : ℝ) δ₂ = (983 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hm, ha2]
    have hhm := hb_31_250
    have hsm := hpb_31_250
    have hha2 := hb_983_5000
    have hnum : binaryEntropy (31 / 250 : ℝ) + (1 - 2 * δ₁) * log2 ((1 - (31 / 250 : ℝ)) / (31 / 250 : ℝ)) * ((9 / 100 : ℝ) - ((9 / 100 : ℝ) + (11 / 100 : ℝ)) / 2) - binaryEntropy δ₁ ≤ (1599237317 / 5000000000 : ℝ) := by
      have hd := hd1_bounds.1
      unfold δ₁ at *
      nlinarith [hhm.2, hsm.1]
    have hq1 := div_le_C1_pos hnum (by norm_num)
    have hq2 := div_ge_C2_pos hha2.1 (by norm_num)
    linarith
  · have hm : binaryConv (((9 / 100 : ℝ) + (11 / 100 : ℝ)) / 2) δ₁ = (31 / 250 : ℝ) := by unfold binaryConv δ₁; norm_num
    have hb2 : binaryConv (11 / 100 : ℝ) δ₂ = (1057 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hm, hb2]
    have hhm := hb_31_250
    have hsm := hpb_31_250
    have hhb2 := hb_1057_5000
    have hnum : binaryEntropy (31 / 250 : ℝ) + (1 - 2 * δ₁) * log2 ((1 - (31 / 250 : ℝ)) / (31 / 250 : ℝ)) * ((11 / 100 : ℝ) - ((9 / 100 : ℝ) + (11 / 100 : ℝ)) / 2) - binaryEntropy δ₁ ≤ (233046603 / 625000000 : ℝ) := by
      have hd := hd1_bounds.1
      unfold δ₁ at *
      nlinarith [hhm.2, hsm.2]
    have hq1 := div_le_C1_pos hnum (by norm_num)
    have hq2 := div_ge_C2_pos hhb2.1 (by norm_num)
    linarith

private lemma fFun_line0_4 {t : ℝ} (ht0 : (11 / 100 : ℝ) ≤ t) (ht1 : t ≤ (13 / 100 : ℝ)) :
    fFun t ≤ (-609 / 500 : ℝ) + (0 : ℝ) * binaryEntropy t := by
  refine fFun_le_on_interval C1_pos C2_pos (t0 := (11 / 100 : ℝ)) (t1 := (13 / 100 : ℝ)) (ak := (-609 / 500 : ℝ)) (bk := (0 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ht0 ht1
  · have hm : binaryConv (((11 / 100 : ℝ) + (13 / 100 : ℝ)) / 2) δ₁ = (357 / 2500 : ℝ) := by unfold binaryConv δ₁; norm_num
    have ha2 : binaryConv (11 / 100 : ℝ) δ₂ = (1057 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hm, ha2]
    have hhm := hb_357_2500
    have hsm := hpb_357_2500
    have hha2 := hb_1057_5000
    have hnum : binaryEntropy (357 / 2500 : ℝ) + (1 - 2 * δ₁) * log2 ((1 - (357 / 2500 : ℝ)) / (357 / 2500 : ℝ)) * ((11 / 100 : ℝ) - ((11 / 100 : ℝ) + (13 / 100 : ℝ)) / 2) - binaryEntropy δ₁ ≤ (372831031 / 1000000000 : ℝ) := by
      have hd := hd1_bounds.1
      unfold δ₁ at *
      nlinarith [hhm.2, hsm.1]
    have hq1 := div_le_C1_pos hnum (by norm_num)
    have hq2 := div_ge_C2_pos hha2.1 (by norm_num)
    linarith
  · have hm : binaryConv (((11 / 100 : ℝ) + (13 / 100 : ℝ)) / 2) δ₁ = (357 / 2500 : ℝ) := by unfold binaryConv δ₁; norm_num
    have hb2 : binaryConv (13 / 100 : ℝ) δ₂ = (1131 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hm, hb2]
    have hhm := hb_357_2500
    have hsm := hpb_357_2500
    have hhb2 := hb_1131_5000
    have hnum : binaryEntropy (357 / 2500 : ℝ) + (1 - 2 * δ₁) * log2 ((1 - (357 / 2500 : ℝ)) / (357 / 2500 : ℝ)) * ((13 / 100 : ℝ) - ((11 / 100 : ℝ) + (13 / 100 : ℝ)) / 2) - binaryEntropy δ₁ ≤ (1053602493 / 2500000000 : ℝ) := by
      have hd := hd1_bounds.1
      unfold δ₁ at *
      nlinarith [hhm.2, hsm.2]
    have hq1 := div_le_C1_pos hnum (by norm_num)
    have hq2 := div_ge_C2_pos hhb2.1 (by norm_num)
    linarith

private lemma fFun_line0_5 {t : ℝ} (ht0 : (13 / 100 : ℝ) ≤ t) (ht1 : t ≤ (17 / 100 : ℝ)) :
    fFun t ≤ (-609 / 500 : ℝ) + (0 : ℝ) * binaryEntropy t := by
  refine fFun_le_on_interval C1_pos C2_pos (t0 := (13 / 100 : ℝ)) (t1 := (17 / 100 : ℝ)) (ak := (-609 / 500 : ℝ)) (bk := (0 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ht0 ht1
  · have hm : binaryConv (((13 / 100 : ℝ) + (17 / 100 : ℝ)) / 2) δ₁ = (171 / 1000 : ℝ) := by unfold binaryConv δ₁; norm_num
    have ha2 : binaryConv (13 / 100 : ℝ) δ₂ = (1131 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hm, ha2]
    have hhm := hb_171_1000
    have hsm := hpb_171_1000
    have hha2 := hb_1131_5000
    have hnum : binaryEntropy (171 / 1000 : ℝ) + (1 - 2 * δ₁) * log2 ((1 - (171 / 1000 : ℝ)) / (171 / 1000 : ℝ)) * ((13 / 100 : ℝ) - ((13 / 100 : ℝ) + (17 / 100 : ℝ)) / 2) - binaryEntropy δ₁ ≤ (528479211 / 1250000000 : ℝ) := by
      have hd := hd1_bounds.1
      unfold δ₁ at *
      nlinarith [hhm.2, hsm.1]
    have hq1 := div_le_C1_pos hnum (by norm_num)
    have hq2 := div_ge_C2_pos hha2.1 (by norm_num)
    linarith
  · have hm : binaryConv (((13 / 100 : ℝ) + (17 / 100 : ℝ)) / 2) δ₁ = (171 / 1000 : ℝ) := by unfold binaryConv δ₁; norm_num
    have hb2 : binaryConv (17 / 100 : ℝ) δ₂ = (1279 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hm, hb2]
    have hhm := hb_171_1000
    have hsm := hpb_171_1000
    have hhb2 := hb_1279_5000
    have hnum : binaryEntropy (171 / 1000 : ℝ) + (1 - 2 * δ₁) * log2 ((1 - (171 / 1000 : ℝ)) / (171 / 1000 : ℝ)) * ((17 / 100 : ℝ) - ((13 / 100 : ℝ) + (17 / 100 : ℝ)) / 2) - binaryEntropy δ₁ ≤ (1271031719 / 2500000000 : ℝ) := by
      have hd := hd1_bounds.1
      unfold δ₁ at *
      nlinarith [hhm.2, hsm.2]
    have hq1 := div_le_C1_pos hnum (by norm_num)
    have hq2 := div_ge_C2_pos hhb2.1 (by norm_num)
    linarith

private lemma fFun_line0_6 {t : ℝ} (ht0 : (17 / 100 : ℝ) ≤ t) (ht1 : t ≤ (21 / 100 : ℝ)) :
    fFun t ≤ (-609 / 500 : ℝ) + (0 : ℝ) * binaryEntropy t := by
  refine fFun_le_on_interval C1_pos C2_pos (t0 := (17 / 100 : ℝ)) (t1 := (21 / 100 : ℝ)) (ak := (-609 / 500 : ℝ)) (bk := (0 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ht0 ht1
  · have hm : binaryConv (((17 / 100 : ℝ) + (21 / 100 : ℝ)) / 2) δ₁ = (1043 / 5000 : ℝ) := by unfold binaryConv δ₁; norm_num
    have ha2 : binaryConv (17 / 100 : ℝ) δ₂ = (1279 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hm, ha2]
    have hhm := hb_1043_5000
    have hsm := hpb_1043_5000
    have hha2 := hb_1279_5000
    have hnum : binaryEntropy (1043 / 5000 : ℝ) + (1 - 2 * δ₁) * log2 ((1 - (1043 / 5000 : ℝ)) / (1043 / 5000 : ℝ)) * ((17 / 100 : ℝ) - ((17 / 100 : ℝ) + (21 / 100 : ℝ)) / 2) - binaryEntropy δ₁ ≤ (635303849 / 1250000000 : ℝ) := by
      have hd := hd1_bounds.1
      unfold δ₁ at *
      nlinarith [hhm.2, hsm.1]
    have hq1 := div_le_C1_pos hnum (by norm_num)
    have hq2 := div_ge_C2_pos hha2.1 (by norm_num)
    linarith
  · have hm : binaryConv (((17 / 100 : ℝ) + (21 / 100 : ℝ)) / 2) δ₁ = (1043 / 5000 : ℝ) := by unfold binaryConv δ₁; norm_num
    have hb2 : binaryConv (21 / 100 : ℝ) δ₂ = (1427 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hm, hb2]
    have hhm := hb_1043_5000
    have hsm := hpb_1043_5000
    have hhb2 := hb_1427_5000
    have hnum : binaryEntropy (1043 / 5000 : ℝ) + (1 - 2 * δ₁) * log2 ((1 - (1043 / 5000 : ℝ)) / (1043 / 5000 : ℝ)) * ((21 / 100 : ℝ) - ((17 / 100 : ℝ) + (21 / 100 : ℝ)) / 2) - binaryEntropy δ₁ ≤ (362858099 / 625000000 : ℝ) := by
      have hd := hd1_bounds.1
      unfold δ₁ at *
      nlinarith [hhm.2, hsm.2]
    have hq1 := div_le_C1_pos hnum (by norm_num)
    have hq2 := div_ge_C2_pos hhb2.1 (by norm_num)
    linarith

private lemma fFun_line0_7 {t : ℝ} (ht0 : (21 / 100 : ℝ) ≤ t) (ht1 : t ≤ (1 / 4 : ℝ)) :
    fFun t ≤ (-609 / 500 : ℝ) + (0 : ℝ) * binaryEntropy t := by
  refine fFun_le_on_interval C1_pos C2_pos (t0 := (21 / 100 : ℝ)) (t1 := (1 / 4 : ℝ)) (ak := (-609 / 500 : ℝ)) (bk := (0 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ht0 ht1
  · have hm : binaryConv (((21 / 100 : ℝ) + (1 / 4 : ℝ)) / 2) δ₁ = (1231 / 5000 : ℝ) := by unfold binaryConv δ₁; norm_num
    have ha2 : binaryConv (21 / 100 : ℝ) δ₂ = (1427 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hm, ha2]
    have hhm := hb_1231_5000
    have hsm := hpb_1231_5000
    have hha2 := hb_1427_5000
    have hnum : binaryEntropy (1231 / 5000 : ℝ) + (1 - 2 * δ₁) * log2 ((1 - (1231 / 5000 : ℝ)) / (1231 / 5000 : ℝ)) * ((21 / 100 : ℝ) - ((21 / 100 : ℝ) + (1 / 4 : ℝ)) / 2) - binaryEntropy δ₁ ≤ (1451150597 / 2500000000 : ℝ) := by
      have hd := hd1_bounds.1
      unfold δ₁ at *
      nlinarith [hhm.2, hsm.1]
    have hq1 := div_le_C1_pos hnum (by norm_num)
    have hq2 := div_ge_C2_pos hha2.1 (by norm_num)
    linarith
  · have hm : binaryConv (((21 / 100 : ℝ) + (1 / 4 : ℝ)) / 2) δ₁ = (1231 / 5000 : ℝ) := by unfold binaryConv δ₁; norm_num
    have hb2 : binaryConv (1 / 4 : ℝ) δ₂ = (63 / 200 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hm, hb2]
    have hhm := hb_1231_5000
    have hsm := hpb_1231_5000
    have hhb2 := hb_63_200
    have hnum : binaryEntropy (1231 / 5000 : ℝ) + (1 - 2 * δ₁) * log2 ((1 - (1231 / 5000 : ℝ)) / (1231 / 5000 : ℝ)) * ((1 / 4 : ℝ) - ((21 / 100 : ℝ) + (1 / 4 : ℝ)) / 2) - binaryEntropy δ₁ ≤ (1602899591 / 2500000000 : ℝ) := by
      have hd := hd1_bounds.1
      unfold δ₁ at *
      nlinarith [hhm.2, hsm.2]
    have hq1 := div_le_C1_pos hnum (by norm_num)
    have hq2 := div_ge_C2_pos hhb2.1 (by norm_num)
    linarith

private lemma fFun_line0_8 {t : ℝ} (ht0 : (1 / 4 : ℝ) ≤ t) (ht1 : t ≤ (7 / 20 : ℝ)) :
    fFun t ≤ (-609 / 500 : ℝ) + (0 : ℝ) * binaryEntropy t := by
  refine fFun_le_on_interval C1_pos C2_pos (t0 := (1 / 4 : ℝ)) (t1 := (7 / 20 : ℝ)) (ak := (-609 / 500 : ℝ)) (bk := (0 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ht0 ht1
  · have hm : binaryConv (((1 / 4 : ℝ) + (7 / 20 : ℝ)) / 2) δ₁ = (39 / 125 : ℝ) := by unfold binaryConv δ₁; norm_num
    have ha2 : binaryConv (1 / 4 : ℝ) δ₂ = (63 / 200 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hm, ha2]
    have hhm := hb_39_125
    have hsm := hpb_39_125
    have hha2 := hb_63_200
    have hnum : binaryEntropy (39 / 125 : ℝ) + (1 - 2 * δ₁) * log2 ((1 - (39 / 125 : ℝ)) / (39 / 125 : ℝ)) * ((1 / 4 : ℝ) - ((1 / 4 : ℝ) + (7 / 20 : ℝ)) / 2) - binaryEntropy δ₁ ≤ (647459533 / 1000000000 : ℝ) := by
      have hd := hd1_bounds.1
      unfold δ₁ at *
      nlinarith [hhm.2, hsm.1]
    have hq1 := div_le_C1_pos hnum (by norm_num)
    have hq2 := div_ge_C2_pos hha2.1 (by norm_num)
    linarith
  · have hm : binaryConv (((1 / 4 : ℝ) + (7 / 20 : ℝ)) / 2) δ₁ = (39 / 125 : ℝ) := by unfold binaryConv δ₁; norm_num
    have hb2 : binaryConv (7 / 20 : ℝ) δ₂ = (389 / 1000 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hm, hb2]
    have hhm := hb_39_125
    have hsm := hpb_39_125
    have hhb2 := hb_389_1000
    have hnum : binaryEntropy (39 / 125 : ℝ) + (1 - 2 * δ₁) * log2 ((1 - (39 / 125 : ℝ)) / (39 / 125 : ℝ)) * ((7 / 20 : ℝ) - ((1 / 4 : ℝ) + (7 / 20 : ℝ)) / 2) - binaryEntropy δ₁ ≤ (11792197 / 15625000 : ℝ) := by
      have hd := hd1_bounds.1
      unfold δ₁ at *
      nlinarith [hhm.2, hsm.2]
    have hq1 := div_le_C1_pos hnum (by norm_num)
    have hq2 := div_ge_C2_pos hhb2.1 (by norm_num)
    linarith

private lemma fFun_line0_9 {t : ℝ} (ht0 : (7 / 20 : ℝ) ≤ t) (ht1 : t ≤ (1 / 2 : ℝ)) :
    fFun t ≤ (-609 / 500 : ℝ) + (0 : ℝ) * binaryEntropy t := by
  refine fFun_le_on_interval C1_pos C2_pos (t0 := (7 / 20 : ℝ)) (t1 := (1 / 2 : ℝ)) (ak := (-609 / 500 : ℝ)) (bk := (0 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ht0 ht1
  · have hm : binaryConv (((7 / 20 : ℝ) + (1 / 2 : ℝ)) / 2) δ₁ = (859 / 2000 : ℝ) := by unfold binaryConv δ₁; norm_num
    have ha2 : binaryConv (7 / 20 : ℝ) δ₂ = (389 / 1000 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hm, ha2]
    have hhm := hb_859_2000
    have hsm := hpb_859_2000
    have hha2 := hb_389_1000
    have hnum : binaryEntropy (859 / 2000 : ℝ) + (1 - 2 * δ₁) * log2 ((1 - (859 / 2000 : ℝ)) / (859 / 2000 : ℝ)) * ((7 / 20 : ℝ) - ((7 / 20 : ℝ) + (1 / 2 : ℝ)) / 2) - binaryEntropy δ₁ ≤ (11911679 / 15625000 : ℝ) := by
      have hd := hd1_bounds.1
      unfold δ₁ at *
      nlinarith [hhm.2, hsm.1]
    have hq1 := div_le_C1_pos hnum (by norm_num)
    have hq2 := div_ge_C2_pos hha2.1 (by norm_num)
    linarith
  · have hm : binaryConv (((7 / 20 : ℝ) + (1 / 2 : ℝ)) / 2) δ₁ = (859 / 2000 : ℝ) := by unfold binaryConv δ₁; norm_num
    have hb2 : binaryConv (1 / 2 : ℝ) δ₂ = (1 / 2 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hm, hb2]
    have hhm := hb_859_2000
    have hsm := hpb_859_2000
    have hhb2 := (⟨by rw [binaryEntropy_half], by rw [binaryEntropy_half]⟩ : (1 : ℝ) ≤ binaryEntropy (1 / 2) ∧ binaryEntropy (1 / 2) ≤ 1)
    have hnum : binaryEntropy (859 / 2000 : ℝ) + (1 - 2 * δ₁) * log2 ((1 - (859 / 2000 : ℝ)) / (859 / 2000 : ℝ)) * ((1 / 2 : ℝ) - ((7 / 20 : ℝ) + (1 / 2 : ℝ)) / 2) - binaryEntropy δ₁ ≤ (164019337 / 200000000 : ℝ) := by
      have hd := hd1_bounds.1
      unfold δ₁ at *
      nlinarith [hhm.2, hsm.2]
    have hq1 := div_le_C1_pos hnum (by norm_num)
    have hq2 := div_ge_C2_pos hhb2.1 (by norm_num)
    linarith

theorem fFun_le_line0 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) : fFun t ≤ -1218 / 1000 := by
  have h : fFun t ≤ (-609 / 500 : ℝ) + (0 : ℝ) * binaryEntropy t := by
    if h0 : t ≤ (1 / 25 : ℝ) then exact fFun_line0_0 (by linarith) h0
    else if h1 : t ≤ (7 / 100 : ℝ) then exact fFun_line0_1 (by linarith) h1
    else if h2 : t ≤ (9 / 100 : ℝ) then exact fFun_line0_2 (by linarith) h2
    else if h3 : t ≤ (11 / 100 : ℝ) then exact fFun_line0_3 (by linarith) h3
    else if h4 : t ≤ (13 / 100 : ℝ) then exact fFun_line0_4 (by linarith) h4
    else if h5 : t ≤ (17 / 100 : ℝ) then exact fFun_line0_5 (by linarith) h5
    else if h6 : t ≤ (21 / 100 : ℝ) then exact fFun_line0_6 (by linarith) h6
    else if h7 : t ≤ (1 / 4 : ℝ) then exact fFun_line0_7 (by linarith) h7
    else if h8 : t ≤ (7 / 20 : ℝ) then exact fFun_line0_8 (by linarith) h8
    else exact fFun_line0_9 (by linarith) ht1
  linarith


private lemma fFun_line1_0 {t : ℝ} (ht0 : (0 : ℝ) ≤ t) (ht1 : t ≤ (1 / 100 : ℝ)) :
    fFun t ≤ (-1257 / 1000 : ℝ) + (1 / 4 : ℝ) * binaryEntropy t := by
  refine fFun_le_on_interval C1_pos C2_pos (t0 := (0 : ℝ)) (t1 := (1 / 100 : ℝ)) (ak := (-1257 / 1000 : ℝ)) (bk := (1 / 4 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ht0 ht1
  · have hm : binaryConv (((0 : ℝ) + (1 / 100 : ℝ)) / 2) δ₁ = (347 / 10000 : ℝ) := by unfold binaryConv δ₁; norm_num
    have ha2 : binaryConv (0 : ℝ) δ₂ = (13 / 100 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hm, ha2]
    have hhm := hb_347_10000
    have hsm := hpb_347_10000
    have hha2 := hb_13_100
    have hha0 := (⟨by rw [binaryEntropy_zero], by rw [binaryEntropy_zero]⟩ : (0 : ℝ) ≤ binaryEntropy 0 ∧ binaryEntropy 0 ≤ 0)
    have hnum : binaryEntropy (347 / 10000 : ℝ) + (1 - 2 * δ₁) * log2 ((1 - (347 / 10000 : ℝ)) / (347 / 10000 : ℝ)) * ((0 : ℝ) - ((0 : ℝ) + (1 / 100 : ℝ)) / 2) - binaryEntropy δ₁ ≤ (5005457 / 10000000000 : ℝ) := by
      have hd := hd1_bounds.1
      unfold δ₁ at *
      nlinarith [hhm.2, hsm.1]
    have hq1 := div_le_C1_pos hnum (by norm_num)
    have hq2 := div_ge_C2_pos hha2.1 (by norm_num)
    nlinarith [hha0.1]
  · have hm : binaryConv (((0 : ℝ) + (1 / 100 : ℝ)) / 2) δ₁ = (347 / 10000 : ℝ) := by unfold binaryConv δ₁; norm_num
    have hb2 : binaryConv (1 / 100 : ℝ) δ₂ = (687 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hm, hb2]
    have hhm := hb_347_10000
    have hsm := hpb_347_10000
    have hhb2 := hb_687_5000
    have hhb0 := hb_1_100
    have hnum : binaryEntropy (347 / 10000 : ℝ) + (1 - 2 * δ₁) * log2 ((1 - (347 / 10000 : ℝ)) / (347 / 10000 : ℝ)) * ((1 / 100 : ℝ) - ((0 : ℝ) + (1 / 100 : ℝ)) / 2) - binaryEntropy δ₁ ≤ (456014637 / 10000000000 : ℝ) := by
      have hd := hd1_bounds.1
      unfold δ₁ at *
      nlinarith [hhm.2, hsm.2]
    have hq1 := div_le_C1_pos hnum (by norm_num)
    have hq2 := div_ge_C2_pos hhb2.1 (by norm_num)
    nlinarith [hhb0.1]

private lemma fFun_line1_1 {t : ℝ} (ht0 : (1 / 100 : ℝ) ≤ t) (ht1 : t ≤ (3 / 100 : ℝ)) :
    fFun t ≤ (-1257 / 1000 : ℝ) + (1 / 4 : ℝ) * binaryEntropy t := by
  refine fFun_le_on_interval C1_pos C2_pos (t0 := (1 / 100 : ℝ)) (t1 := (3 / 100 : ℝ)) (ak := (-1257 / 1000 : ℝ)) (bk := (1 / 4 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ht0 ht1
  · have hm : binaryConv (((1 / 100 : ℝ) + (3 / 100 : ℝ)) / 2) δ₁ = (61 / 1250 : ℝ) := by unfold binaryConv δ₁; norm_num
    have ha2 : binaryConv (1 / 100 : ℝ) δ₂ = (687 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hm, ha2]
    have hhm := hb_61_1250
    have hsm := hpb_61_1250
    have hha2 := hb_687_5000
    have hha0 := hb_1_100
    have hnum : binaryEntropy (61 / 1250 : ℝ) + (1 - 2 * δ₁) * log2 ((1 - (61 / 1250 : ℝ)) / (61 / 1250 : ℝ)) * ((1 / 100 : ℝ) - ((1 / 100 : ℝ) + (3 / 100 : ℝ)) / 2) - binaryEntropy δ₁ ≤ (46609927 / 1000000000 : ℝ) := by
      have hd := hd1_bounds.1
      unfold δ₁ at *
      nlinarith [hhm.2, hsm.1]
    have hq1 := div_le_C1_pos hnum (by norm_num)
    have hq2 := div_ge_C2_pos hha2.1 (by norm_num)
    nlinarith [hha0.1]
  · have hm : binaryConv (((1 / 100 : ℝ) + (3 / 100 : ℝ)) / 2) δ₁ = (61 / 1250 : ℝ) := by unfold binaryConv δ₁; norm_num
    have hb2 : binaryConv (3 / 100 : ℝ) δ₂ = (761 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hm, hb2]
    have hhm := hb_61_1250
    have hsm := hpb_61_1250
    have hhb2 := hb_761_5000
    have hhb0 := hb_3_100
    have hnum : binaryEntropy (61 / 1250 : ℝ) + (1 - 2 * δ₁) * log2 ((1 - (61 / 1250 : ℝ)) / (61 / 1250 : ℝ)) * ((3 / 100 : ℝ) - ((1 / 100 : ℝ) + (3 / 100 : ℝ)) / 2) - binaryEntropy δ₁ ≤ (317910253 / 2500000000 : ℝ) := by
      have hd := hd1_bounds.1
      unfold δ₁ at *
      nlinarith [hhm.2, hsm.2]
    have hq1 := div_le_C1_pos hnum (by norm_num)
    have hq2 := div_ge_C2_pos hhb2.1 (by norm_num)
    nlinarith [hhb0.1]

private lemma fFun_line1_2 {t : ℝ} (ht0 : (3 / 100 : ℝ) ≤ t) (ht1 : t ≤ (1 / 10 : ℝ)) :
    fFun t ≤ (-1257 / 1000 : ℝ) + (1 / 4 : ℝ) * binaryEntropy t := by
  refine fFun_le_on_interval C1_pos C2_pos (t0 := (3 / 100 : ℝ)) (t1 := (1 / 10 : ℝ)) (ak := (-1257 / 1000 : ℝ)) (bk := (1 / 4 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ht0 ht1
  · have hm : binaryConv (((3 / 100 : ℝ) + (1 / 10 : ℝ)) / 2) δ₁ = (911 / 10000 : ℝ) := by unfold binaryConv δ₁; norm_num
    have ha2 : binaryConv (3 / 100 : ℝ) δ₂ = (761 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hm, ha2]
    have hhm := hb_911_10000
    have hsm := hpb_911_10000
    have hha2 := hb_761_5000
    have hha0 := hb_3_100
    have hnum : binaryEntropy (911 / 10000 : ℝ) + (1 - 2 * δ₁) * log2 ((1 - (911 / 10000 : ℝ)) / (911 / 10000 : ℝ)) * ((3 / 100 : ℝ) - ((3 / 100 : ℝ) + (1 / 10 : ℝ)) / 2) - binaryEntropy δ₁ ≤ (682795629 / 5000000000 : ℝ) := by
      have hd := hd1_bounds.1
      unfold δ₁ at *
      nlinarith [hhm.2, hsm.1]
    have hq1 := div_le_C1_pos hnum (by norm_num)
    have hq2 := div_ge_C2_pos hha2.1 (by norm_num)
    nlinarith [hha0.1]
  · have hm : binaryConv (((3 / 100 : ℝ) + (1 / 10 : ℝ)) / 2) δ₁ = (911 / 10000 : ℝ) := by unfold binaryConv δ₁; norm_num
    have hb2 : binaryConv (1 / 10 : ℝ) δ₂ = (51 / 250 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hm, hb2]
    have hhm := hb_911_10000
    have hsm := hpb_911_10000
    have hhb2 := hb_51_250
    have hhb0 := hb_1_10
    have hnum : binaryEntropy (911 / 10000 : ℝ) + (1 - 2 * δ₁) * log2 ((1 - (911 / 10000 : ℝ)) / (911 / 10000 : ℝ)) * ((1 / 10 : ℝ) - ((3 / 100 : ℝ) + (1 / 10 : ℝ)) / 2) - binaryEntropy δ₁ ≤ (17746147 / 50000000 : ℝ) := by
      have hd := hd1_bounds.1
      unfold δ₁ at *
      nlinarith [hhm.2, hsm.2]
    have hq1 := div_le_C1_pos hnum (by norm_num)
    have hq2 := div_ge_C2_pos hhb2.1 (by norm_num)
    nlinarith [hhb0.1]

private lemma fFun_line1_3 {t : ℝ} (ht0 : (1 / 10 : ℝ) ≤ t) (ht1 : t ≤ (1 / 4 : ℝ)) :
    fFun t ≤ (-1257 / 1000 : ℝ) + (1 / 4 : ℝ) * binaryEntropy t := by
  refine fFun_le_on_interval C1_pos C2_pos (t0 := (1 / 10 : ℝ)) (t1 := (1 / 4 : ℝ)) (ak := (-1257 / 1000 : ℝ)) (bk := (1 / 4 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ht0 ht1
  · have hm : binaryConv (((1 / 10 : ℝ) + (1 / 4 : ℝ)) / 2) δ₁ = (389 / 2000 : ℝ) := by unfold binaryConv δ₁; norm_num
    have ha2 : binaryConv (1 / 10 : ℝ) δ₂ = (51 / 250 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hm, ha2]
    have hhm := hb_389_2000
    have hsm := hpb_389_2000
    have hha2 := hb_51_250
    have hha0 := hb_1_10
    have hnum : binaryEntropy (389 / 2000 : ℝ) + (1 - 2 * δ₁) * log2 ((1 - (389 / 2000 : ℝ)) / (389 / 2000 : ℝ)) * ((1 / 10 : ℝ) - ((1 / 10 : ℝ) + (1 / 4 : ℝ)) / 2) - binaryEntropy δ₁ ≤ (371868963 / 1000000000 : ℝ) := by
      have hd := hd1_bounds.1
      unfold δ₁ at *
      nlinarith [hhm.2, hsm.1]
    have hq1 := div_le_C1_pos hnum (by norm_num)
    have hq2 := div_ge_C2_pos hha2.1 (by norm_num)
    nlinarith [hha0.1]
  · have hm : binaryConv (((1 / 10 : ℝ) + (1 / 4 : ℝ)) / 2) δ₁ = (389 / 2000 : ℝ) := by unfold binaryConv δ₁; norm_num
    have hb2 : binaryConv (1 / 4 : ℝ) δ₂ = (63 / 200 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hm, hb2]
    have hhm := hb_389_2000
    have hsm := hpb_389_2000
    have hhb2 := hb_63_200
    have hhb0 := hb_1_4
    have hnum : binaryEntropy (389 / 2000 : ℝ) + (1 - 2 * δ₁) * log2 ((1 - (389 / 2000 : ℝ)) / (389 / 2000 : ℝ)) * ((1 / 4 : ℝ) - ((1 / 10 : ℝ) + (1 / 4 : ℝ)) / 2) - binaryEntropy δ₁ ≤ (330467589 / 500000000 : ℝ) := by
      have hd := hd1_bounds.1
      unfold δ₁ at *
      nlinarith [hhm.2, hsm.2]
    have hq1 := div_le_C1_pos hnum (by norm_num)
    have hq2 := div_ge_C2_pos hhb2.1 (by norm_num)
    nlinarith [hhb0.1]

private lemma fFun_line1_4 {t : ℝ} (ht0 : (1 / 4 : ℝ) ≤ t) (ht1 : t ≤ (1 / 2 : ℝ)) :
    fFun t ≤ (-1257 / 1000 : ℝ) + (1 / 4 : ℝ) * binaryEntropy t := by
  refine fFun_le_on_interval C1_pos C2_pos (t0 := (1 / 4 : ℝ)) (t1 := (1 / 2 : ℝ)) (ak := (-1257 / 1000 : ℝ)) (bk := (1 / 4 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ht0 ht1
  · have hm : binaryConv (((1 / 4 : ℝ) + (1 / 2 : ℝ)) / 2) δ₁ = (153 / 400 : ℝ) := by unfold binaryConv δ₁; norm_num
    have ha2 : binaryConv (1 / 4 : ℝ) δ₂ = (63 / 200 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hm, ha2]
    have hhm := hb_153_400
    have hsm := hpb_153_400
    have hha2 := hb_63_200
    have hha0 := hb_1_4
    have hnum : binaryEntropy (153 / 400 : ℝ) + (1 - 2 * δ₁) * log2 ((1 - (153 / 400 : ℝ)) / (153 / 400 : ℝ)) * ((1 / 4 : ℝ) - ((1 / 4 : ℝ) + (1 / 2 : ℝ)) / 2) - binaryEntropy δ₁ ≤ (136841817 / 200000000 : ℝ) := by
      have hd := hd1_bounds.1
      unfold δ₁ at *
      nlinarith [hhm.2, hsm.1]
    have hq1 := div_le_C1_pos hnum (by norm_num)
    have hq2 := div_ge_C2_pos hha2.1 (by norm_num)
    nlinarith [hha0.1]
  · have hm : binaryConv (((1 / 4 : ℝ) + (1 / 2 : ℝ)) / 2) δ₁ = (153 / 400 : ℝ) := by unfold binaryConv δ₁; norm_num
    have hb2 : binaryConv (1 / 2 : ℝ) δ₂ = (1 / 2 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hm, hb2]
    have hhm := hb_153_400
    have hsm := hpb_153_400
    have hhb2 := (⟨by rw [binaryEntropy_half], by rw [binaryEntropy_half]⟩ : (1 : ℝ) ≤ binaryEntropy (1 / 2) ∧ binaryEntropy (1 / 2) ≤ 1)
    have hhb0 := (⟨by rw [binaryEntropy_half], by rw [binaryEntropy_half]⟩ : (1 : ℝ) ≤ binaryEntropy (1 / 2) ∧ binaryEntropy (1 / 2) ≤ 1)
    have hnum : binaryEntropy (153 / 400 : ℝ) + (1 - 2 * δ₁) * log2 ((1 - (153 / 400 : ℝ)) / (153 / 400 : ℝ)) * ((1 / 2 : ℝ) - ((1 / 4 : ℝ) + (1 / 2 : ℝ)) / 2) - binaryEntropy δ₁ ≤ (338635707 / 400000000 : ℝ) := by
      have hd := hd1_bounds.1
      unfold δ₁ at *
      nlinarith [hhm.2, hsm.2]
    have hq1 := div_le_C1_pos hnum (by norm_num)
    have hq2 := div_ge_C2_pos hhb2.1 (by norm_num)
    nlinarith [hhb0.1]

theorem fFun_le_line1 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    fFun t ≤ -1257 / 1000 + (1 / 4) * binaryEntropy t := by
  if h0 : t ≤ (1 / 100 : ℝ) then exact fFun_line1_0 (by linarith) h0
  else if h1 : t ≤ (3 / 100 : ℝ) then exact fFun_line1_1 (by linarith) h1
  else if h2 : t ≤ (1 / 10 : ℝ) then exact fFun_line1_2 (by linarith) h2
  else if h3 : t ≤ (1 / 4 : ℝ) then exact fFun_line1_3 (by linarith) h3
  else exact fFun_line1_4 (by linarith) ht1


/-! ### 4. Global 2D Upper Bound `min (B1 a x₃) (B2A a x₃) ≤ 2035 / 1000` (12 Strips) -/

private lemma strip_0 {a x₃ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (hx0 : (0 : ℝ) ≤ x₃) (hx1 : x₃ ≤ (1 / 100 : ℝ)) :
    min (B1 a x₃) (B2A a x₃) ≤ 2035 / 1000 := by
  refine strip_cert_line1 C1_pos C2_pos mgl_ratio_le (x0 := (0 : ℝ)) (x1 := (1 / 100 : ℝ))
    (ac := (1 / 20 : ℝ)) (U := 2035 / 1000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ha0 ha1 hx0 hx1
  · unfold B1 B1_a B1_x η₁
    have hca : binaryConv (1 / 20 : ℝ) δ₂ = (167 / 1000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx : binaryConv (1 / 100 : ℝ) δ₂ = (687 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hca, hcx]
    have h1 := div_le_C1_pos (by linarith [hb_1_20.1] : 1 - binaryEntropy (1 / 20 : ℝ) ≤ (178401 / 250000 : ℝ)) (by norm_num)
    have h2 := div_ge_2C2_pos (by linarith [hb_167_1000.2] : (349203 / 1000000 : ℝ) ≤ 1 - binaryEntropy (167 / 1000 : ℝ)) (by norm_num)
    have h3 := div_ge_2C2_pos (by linarith [hb_687_5000.2] : (42261 / 100000 : ℝ) ≤ 1 - binaryEntropy (687 / 5000 : ℝ)) (by norm_num)
    linarith [show -(1 - binaryEntropy (687 / 5000 : ℝ)) / (2 * C₂) = -((1 - binaryEntropy (687 / 5000 : ℝ)) / (2 * C₂)) by ring]
  · have hca : binaryConv (1 / 20 : ℝ) δ₂ = (167 / 1000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcm : binaryConv (((0 : ℝ) + (1 / 100 : ℝ)) / 2) δ₂ = (1337 / 10000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx0 : binaryConv (0 : ℝ) δ₁ = (3 / 100 : ℝ) := by unfold binaryConv δ₁; norm_num
    have hxm_eq : ((0 : ℝ) + (1 / 100 : ℝ)) / 2 = (1 / 200 : ℝ) := by norm_num
    rw [hca, hcm, hcx0, hxm_eq]
    have hq0 := div_le_2C2_pos C1_bounds.2 (by norm_num)
    have hqa := div_le_2C2_pos (by linarith [hb_167_1000.2, hd2_bounds.1] : binaryEntropy (167 / 1000 : ℝ) - binaryEntropy δ₂ ≤ (1167 / 12500 : ℝ)) (by norm_num)
    have hnum : binaryEntropy (1337 / 10000 : ℝ) + (1 - 2 * δ₂) * log2 ((1 - (1337 / 10000 : ℝ)) / (1337 / 10000 : ℝ)) *
        ((0 : ℝ) - (1 / 200 : ℝ)) - binaryEntropy (3 / 100 : ℝ) +
        binaryEntropy δ₁ + binaryEntropy δ₂ ≤ (5574841479 / 5000000000 : ℝ) := by
      have hm := hb_1337_10000.2
      have hs := hpb_1337_10000.1
      have hx := hb_3_100.1
      have h1 := hd1_bounds.2
      have h2 := hd2_bounds.2
      unfold δ₂ at *
      nlinarith
    have hqx := div_le_2C2_pos hnum (by norm_num)
    have hf : -1257 / 1000 + (1 / 4) * (binaryEntropy (1 / 200 : ℝ) + log2 ((1 - (1 / 200 : ℝ)) / (1 / 200 : ℝ)) * ((0 : ℝ) - (1 / 200 : ℝ))) ≤ (-1004153423 / 800000000 : ℝ) := by
      have h1 := hb_1_200.2
      have h2 := hpb_1_200.1
      nlinarith
    linarith
  · have hca : binaryConv (1 / 20 : ℝ) δ₂ = (167 / 1000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcm : binaryConv (((0 : ℝ) + (1 / 100 : ℝ)) / 2) δ₂ = (1337 / 10000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx1 : binaryConv (1 / 100 : ℝ) δ₁ = (197 / 5000 : ℝ) := by unfold binaryConv δ₁; norm_num
    have hxm_eq : ((0 : ℝ) + (1 / 100 : ℝ)) / 2 = (1 / 200 : ℝ) := by norm_num
    rw [hca, hcm, hcx1, hxm_eq]
    have hq0 := div_le_2C2_pos C1_bounds.2 (by norm_num)
    have hqa := div_le_2C2_pos (by linarith [hb_167_1000.2, hd2_bounds.1] : binaryEntropy (167 / 1000 : ℝ) - binaryEntropy δ₂ ≤ (1167 / 12500 : ℝ)) (by norm_num)
    have hnum : binaryEntropy (1337 / 10000 : ℝ) + (1 - 2 * δ₂) * log2 ((1 - (1337 / 10000 : ℝ)) / (1337 / 10000 : ℝ)) *
        ((1 / 100 : ℝ) - (1 / 200 : ℝ)) - binaryEntropy (197 / 5000 : ℝ) +
        binaryEntropy δ₁ + binaryEntropy δ₂ ≤ (2724436779 / 2500000000 : ℝ) := by
      have hm := hb_1337_10000.2
      have hs := hpb_1337_10000.2
      have hx := hb_197_5000.1
      have h1 := hd1_bounds.2
      have h2 := hd2_bounds.2
      unfold δ₂ at *
      nlinarith
    have hqx := div_le_2C2_pos hnum (by norm_num)
    have hf : -1257 / 1000 + (1 / 4) * (binaryEntropy (1 / 200 : ℝ) + log2 ((1 - (1 / 200 : ℝ)) / (1 / 200 : ℝ)) * ((1 / 100 : ℝ) - (1 / 200 : ℝ))) ≤ (-39555207 / 32000000 : ℝ) := by
      have h1 := hb_1_200.2
      have h2 := hpb_1_200.2
      nlinarith
    linarith

private lemma strip_1 {a x₃ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (hx0 : (1 / 100 : ℝ) ≤ x₃) (hx1 : x₃ ≤ (1 / 40 : ℝ)) :
    min (B1 a x₃) (B2A a x₃) ≤ 2035 / 1000 := by
  refine strip_cert_line1 C1_pos C2_pos mgl_ratio_le (x0 := (1 / 100 : ℝ)) (x1 := (1 / 40 : ℝ))
    (ac := (3 / 50 : ℝ)) (U := 2035 / 1000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ha0 ha1 hx0 hx1
  · unfold B1 B1_a B1_x η₁
    have hca : binaryConv (3 / 50 : ℝ) δ₂ = (109 / 625 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx : binaryConv (1 / 40 : ℝ) δ₂ = (297 / 2000 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hca, hcx]
    have h1 := div_le_C1_pos (by linarith [hb_3_50.1] : 1 - binaryEntropy (3 / 50 : ℝ) ≤ (168139 / 250000 : ℝ)) (by norm_num)
    have h2 := div_ge_2C2_pos (by linarith [hb_109_625.2] : (332327 / 1000000 : ℝ) ≤ 1 - binaryEntropy (109 / 625 : ℝ)) (by norm_num)
    have h3 := div_ge_2C2_pos (by linarith [hb_297_2000.2] : (15757 / 40000 : ℝ) ≤ 1 - binaryEntropy (297 / 2000 : ℝ)) (by norm_num)
    linarith [show -(1 - binaryEntropy (297 / 2000 : ℝ)) / (2 * C₂) = -((1 - binaryEntropy (297 / 2000 : ℝ)) / (2 * C₂)) by ring]
  · have hca : binaryConv (3 / 50 : ℝ) δ₂ = (109 / 625 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcm : binaryConv (((1 / 100 : ℝ) + (1 / 40 : ℝ)) / 2) δ₂ = (2859 / 20000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx0 : binaryConv (1 / 100 : ℝ) δ₁ = (197 / 5000 : ℝ) := by unfold binaryConv δ₁; norm_num
    have hxm_eq : ((1 / 100 : ℝ) + (1 / 40 : ℝ)) / 2 = (7 / 400 : ℝ) := by norm_num
    rw [hca, hcm, hcx0, hxm_eq]
    have hq0 := div_le_2C2_pos C1_bounds.2 (by norm_num)
    have hqa := div_le_2C2_pos (by linarith [hb_109_625.2, hd2_bounds.1] : binaryEntropy (109 / 625 : ℝ) - binaryEntropy δ₂ ≤ (27559 / 250000 : ℝ)) (by norm_num)
    have hnum : binaryEntropy (2859 / 20000 : ℝ) + (1 - 2 * δ₂) * log2 ((1 - (2859 / 20000 : ℝ)) / (2859 / 20000 : ℝ)) *
        ((1 / 100 : ℝ) - (7 / 400 : ℝ)) - binaryEntropy (197 / 5000 : ℝ) +
        binaryEntropy δ₁ + binaryEntropy δ₂ ≤ (5449367663 / 5000000000 : ℝ) := by
      have hm := hb_2859_20000.2
      have hs := hpb_2859_20000.1
      have hx := hb_197_5000.1
      have h1 := hd1_bounds.2
      have h2 := hd2_bounds.2
      unfold δ₂ at *
      nlinarith
    have hqx := div_le_2C2_pos hnum (by norm_num)
    have hf : -1257 / 1000 + (1 / 4) * (binaryEntropy (7 / 400 : ℝ) + log2 ((1 - (7 / 400 : ℝ)) / (7 / 400 : ℝ)) * ((1 / 100 : ℝ) - (7 / 400 : ℝ))) ≤ (-1977767487 / 1600000000 : ℝ) := by
      have h1 := hb_7_400.2
      have h2 := hpb_7_400.1
      nlinarith
    linarith
  · have hca : binaryConv (3 / 50 : ℝ) δ₂ = (109 / 625 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcm : binaryConv (((1 / 100 : ℝ) + (1 / 40 : ℝ)) / 2) δ₂ = (2859 / 20000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx1 : binaryConv (1 / 40 : ℝ) δ₁ = (107 / 2000 : ℝ) := by unfold binaryConv δ₁; norm_num
    have hxm_eq : ((1 / 100 : ℝ) + (1 / 40 : ℝ)) / 2 = (7 / 400 : ℝ) := by norm_num
    rw [hca, hcm, hcx1, hxm_eq]
    have hq0 := div_le_2C2_pos C1_bounds.2 (by norm_num)
    have hqa := div_le_2C2_pos (by linarith [hb_109_625.2, hd2_bounds.1] : binaryEntropy (109 / 625 : ℝ) - binaryEntropy δ₂ ≤ (27559 / 250000 : ℝ)) (by norm_num)
    have hnum : binaryEntropy (2859 / 20000 : ℝ) + (1 - 2 * δ₂) * log2 ((1 - (2859 / 20000 : ℝ)) / (2859 / 20000 : ℝ)) *
        ((1 / 40 : ℝ) - (7 / 400 : ℝ)) - binaryEntropy (107 / 2000 : ℝ) +
        binaryEntropy δ₁ + binaryEntropy δ₂ ≤ (2114012957 / 2000000000 : ℝ) := by
      have hm := hb_2859_20000.2
      have hs := hpb_2859_20000.2
      have hx := hb_107_2000.1
      have h1 := hd1_bounds.2
      have h2 := hd2_bounds.2
      unfold δ₂ at *
      nlinarith
    have hqx := div_le_2C2_pos hnum (by norm_num)
    have hf : -1257 / 1000 + (1 / 4) * (binaryEntropy (7 / 400 : ℝ) + log2 ((1 - (7 / 400 : ℝ)) / (7 / 400 : ℝ)) * ((1 / 40 : ℝ) - (7 / 400 : ℝ))) ≤ (-242862663 / 200000000 : ℝ) := by
      have h1 := hb_7_400.2
      have h2 := hpb_7_400.2
      nlinarith
    linarith

private lemma strip_2 {a x₃ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (hx0 : (1 / 40 : ℝ) ≤ x₃) (hx1 : x₃ ≤ (7 / 200 : ℝ)) :
    min (B1 a x₃) (B2A a x₃) ≤ 2035 / 1000 := by
  refine strip_cert_line0 C1_pos C2_pos mgl_ratio_le (x0 := (1 / 40 : ℝ)) (x1 := (7 / 200 : ℝ))
    (ac := (7 / 100 : ℝ)) (U := 2035 / 1000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ha0 ha1 hx0 hx1
  · unfold B1 B1_a B1_x η₁
    have hca : binaryConv (7 / 100 : ℝ) δ₂ = (909 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx : binaryConv (7 / 200 : ℝ) δ₂ = (1559 / 10000 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hca, hcx]
    have h1 := div_le_C1_pos (by linarith [hb_7_100.1] : 1 - binaryEntropy (7 / 100 : ℝ) ≤ (317039 / 500000 : ℝ)) (by norm_num)
    have h2 := div_ge_2C2_pos (by linarith [hb_909_5000.2] : (79 / 250 : ℝ) ≤ 1 - binaryEntropy (909 / 5000 : ℝ)) (by norm_num)
    have h3 := div_ge_2C2_pos (by linarith [hb_1559_10000.2] : (93897 / 250000 : ℝ) ≤ 1 - binaryEntropy (1559 / 10000 : ℝ)) (by norm_num)
    linarith [show -(1 - binaryEntropy (1559 / 10000 : ℝ)) / (2 * C₂) = -((1 - binaryEntropy (1559 / 10000 : ℝ)) / (2 * C₂)) by ring]
  · have hca : binaryConv (7 / 100 : ℝ) δ₂ = (909 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcm : binaryConv (((1 / 40 : ℝ) + (7 / 200 : ℝ)) / 2) δ₂ = (761 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx0 : binaryConv (1 / 40 : ℝ) δ₁ = (107 / 2000 : ℝ) := by unfold binaryConv δ₁; norm_num
    rw [hca, hcm, hcx0]
    have hq0 := div_le_2C2_pos C1_bounds.2 (by norm_num)
    have hqa := div_le_2C2_pos (by linarith [hb_909_5000.2, hd2_bounds.1] : binaryEntropy (909 / 5000 : ℝ) - binaryEntropy δ₂ ≤ (126563 / 1000000 : ℝ)) (by norm_num)
    have hnum : binaryEntropy (761 / 5000 : ℝ) + (1 - 2 * δ₂) * log2 ((1 - (761 / 5000 : ℝ)) / (761 / 5000 : ℝ)) *
        ((1 / 40 : ℝ) - ((1 / 40 : ℝ) + (7 / 200 : ℝ)) / 2) - binaryEntropy (107 / 2000 : ℝ) +
        binaryEntropy δ₁ + binaryEntropy δ₂ ≤ (10569033139 / 10000000000 : ℝ) := by
      have hm := hb_761_5000.2
      have hs := hpb_761_5000.1
      have hx := hb_107_2000.1
      have h1 := hd1_bounds.2
      have h2 := hd2_bounds.2
      unfold δ₂ at *
      nlinarith
    have hqx := div_le_2C2_pos hnum (by norm_num)
    linarith
  · have hca : binaryConv (7 / 100 : ℝ) δ₂ = (909 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcm : binaryConv (((1 / 40 : ℝ) + (7 / 200 : ℝ)) / 2) δ₂ = (761 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx1 : binaryConv (7 / 200 : ℝ) δ₁ = (629 / 10000 : ℝ) := by unfold binaryConv δ₁; norm_num
    rw [hca, hcm, hcx1]
    have hq0 := div_le_2C2_pos C1_bounds.2 (by norm_num)
    have hqa := div_le_2C2_pos (by linarith [hb_909_5000.2, hd2_bounds.1] : binaryEntropy (909 / 5000 : ℝ) - binaryEntropy δ₂ ≤ (126563 / 1000000 : ℝ)) (by norm_num)
    have hnum : binaryEntropy (761 / 5000 : ℝ) + (1 - 2 * δ₂) * log2 ((1 - (761 / 5000 : ℝ)) / (761 / 5000 : ℝ)) *
        ((7 / 200 : ℝ) - ((1 / 40 : ℝ) + (7 / 200 : ℝ)) / 2) - binaryEntropy (629 / 10000 : ℝ) +
        binaryEntropy δ₁ + binaryEntropy δ₂ ≤ (10374707009 / 10000000000 : ℝ) := by
      have hm := hb_761_5000.2
      have hs := hpb_761_5000.2
      have hx := hb_629_10000.1
      have h1 := hd1_bounds.2
      have h2 := hd2_bounds.2
      unfold δ₂ at *
      nlinarith
    have hqx := div_le_2C2_pos hnum (by norm_num)
    linarith

private lemma strip_3 {a x₃ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (hx0 : (7 / 200 : ℝ) ≤ x₃) (hx1 : x₃ ≤ (1 / 20 : ℝ)) :
    min (B1 a x₃) (B2A a x₃) ≤ 2035 / 1000 := by
  refine strip_cert_line0 C1_pos C2_pos mgl_ratio_le (x0 := (7 / 200 : ℝ)) (x1 := (1 / 20 : ℝ))
    (ac := (2 / 25 : ℝ)) (U := 2035 / 1000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ha0 ha1 hx0 hx1
  · unfold B1 B1_a B1_x η₁
    have hca : binaryConv (2 / 25 : ℝ) δ₂ = (473 / 2500 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx : binaryConv (1 / 20 : ℝ) δ₂ = (167 / 1000 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hca, hcx]
    have h1 := div_le_C1_pos (by linarith [hb_2_25.1] : 1 - binaryEntropy (2 / 25 : ℝ) ≤ (298911 / 500000 : ℝ)) (by norm_num)
    have h2 := div_ge_2C2_pos (by linarith [hb_473_2500.2] : (75051 / 250000 : ℝ) ≤ 1 - binaryEntropy (473 / 2500 : ℝ)) (by norm_num)
    have h3 := div_ge_2C2_pos (by linarith [hb_167_1000.2] : (349203 / 1000000 : ℝ) ≤ 1 - binaryEntropy (167 / 1000 : ℝ)) (by norm_num)
    linarith [show -(1 - binaryEntropy (167 / 1000 : ℝ)) / (2 * C₂) = -((1 - binaryEntropy (167 / 1000 : ℝ)) / (2 * C₂)) by ring]
  · have hca : binaryConv (2 / 25 : ℝ) δ₂ = (473 / 2500 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcm : binaryConv (((7 / 200 : ℝ) + (1 / 20 : ℝ)) / 2) δ₂ = (3229 / 20000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx0 : binaryConv (7 / 200 : ℝ) δ₁ = (629 / 10000 : ℝ) := by unfold binaryConv δ₁; norm_num
    rw [hca, hcm, hcx0]
    have hq0 := div_le_2C2_pos C1_bounds.2 (by norm_num)
    have hqa := div_le_2C2_pos (by linarith [hb_473_2500.2, hd2_bounds.1] : binaryEntropy (473 / 2500 : ℝ) - binaryEntropy δ₂ ≤ (142359 / 1000000 : ℝ)) (by norm_num)
    have hnum : binaryEntropy (3229 / 20000 : ℝ) + (1 - 2 * δ₂) * log2 ((1 - (3229 / 20000 : ℝ)) / (3229 / 20000 : ℝ)) *
        ((7 / 200 : ℝ) - ((7 / 200 : ℝ) + (1 / 20 : ℝ)) / 2) - binaryEntropy (629 / 10000 : ℝ) +
        binaryEntropy δ₁ + binaryEntropy δ₂ ≤ (2593901789 / 2500000000 : ℝ) := by
      have hm := hb_3229_20000.2
      have hs := hpb_3229_20000.1
      have hx := hb_629_10000.1
      have h1 := hd1_bounds.2
      have h2 := hd2_bounds.2
      unfold δ₂ at *
      nlinarith
    have hqx := div_le_2C2_pos hnum (by norm_num)
    linarith
  · have hca : binaryConv (2 / 25 : ℝ) δ₂ = (473 / 2500 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcm : binaryConv (((7 / 200 : ℝ) + (1 / 20 : ℝ)) / 2) δ₂ = (3229 / 20000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx1 : binaryConv (1 / 20 : ℝ) δ₁ = (77 / 1000 : ℝ) := by unfold binaryConv δ₁; norm_num
    rw [hca, hcm, hcx1]
    have hq0 := div_le_2C2_pos C1_bounds.2 (by norm_num)
    have hqa := div_le_2C2_pos (by linarith [hb_473_2500.2, hd2_bounds.1] : binaryEntropy (473 / 2500 : ℝ) - binaryEntropy δ₂ ≤ (142359 / 1000000 : ℝ)) (by norm_num)
    have hnum : binaryEntropy (3229 / 20000 : ℝ) + (1 - 2 * δ₂) * log2 ((1 - (3229 / 20000 : ℝ)) / (3229 / 20000 : ℝ)) *
        ((1 / 20 : ℝ) - ((7 / 200 : ℝ) + (1 / 20 : ℝ)) / 2) - binaryEntropy (77 / 1000 : ℝ) +
        binaryEntropy δ₁ + binaryEntropy δ₂ ≤ (2022548591 / 2000000000 : ℝ) := by
      have hm := hb_3229_20000.2
      have hs := hpb_3229_20000.2
      have hx := hb_77_1000.1
      have h1 := hd1_bounds.2
      have h2 := hd2_bounds.2
      unfold δ₂ at *
      nlinarith
    have hqx := div_le_2C2_pos hnum (by norm_num)
    linarith

private lemma strip_4 {a x₃ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (hx0 : (1 / 20 : ℝ) ≤ x₃) (hx1 : x₃ ≤ (2 / 25 : ℝ)) :
    min (B1 a x₃) (B2A a x₃) ≤ 2035 / 1000 := by
  refine strip_cert_line0 C1_pos C2_pos mgl_ratio_le (x0 := (1 / 20 : ℝ)) (x1 := (2 / 25 : ℝ))
    (ac := (1 / 10 : ℝ)) (U := 2035 / 1000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ha0 ha1 hx0 hx1
  · unfold B1 B1_a B1_x η₁
    have hca : binaryConv (1 / 10 : ℝ) δ₂ = (51 / 250 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx : binaryConv (2 / 25 : ℝ) δ₂ = (473 / 2500 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hca, hcx]
    have h1 := div_le_C1_pos (by linarith [hb_1_10.1] : 1 - binaryEntropy (1 / 10 : ℝ) ≤ (265503 / 500000 : ℝ)) (by norm_num)
    have h2 := div_ge_2C2_pos (by linarith [hb_51_250.2] : (135071 / 500000 : ℝ) ≤ 1 - binaryEntropy (51 / 250 : ℝ)) (by norm_num)
    have h3 := div_ge_2C2_pos (by linarith [hb_473_2500.2] : (75051 / 250000 : ℝ) ≤ 1 - binaryEntropy (473 / 2500 : ℝ)) (by norm_num)
    linarith [show -(1 - binaryEntropy (473 / 2500 : ℝ)) / (2 * C₂) = -((1 - binaryEntropy (473 / 2500 : ℝ)) / (2 * C₂)) by ring]
  · have hca : binaryConv (1 / 10 : ℝ) δ₂ = (51 / 250 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcm : binaryConv (((1 / 20 : ℝ) + (2 / 25 : ℝ)) / 2) δ₂ = (1781 / 10000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx0 : binaryConv (1 / 20 : ℝ) δ₁ = (77 / 1000 : ℝ) := by unfold binaryConv δ₁; norm_num
    rw [hca, hcm, hcx0]
    have hq0 := div_le_2C2_pos C1_bounds.2 (by norm_num)
    have hqa := div_le_2C2_pos (by linarith [hb_51_250.2, hd2_bounds.1] : binaryEntropy (51 / 250 : ℝ) - binaryEntropy δ₂ ≤ (172421 / 1000000 : ℝ)) (by norm_num)
    have hnum : binaryEntropy (1781 / 10000 : ℝ) + (1 - 2 * δ₂) * log2 ((1 - (1781 / 10000 : ℝ)) / (1781 / 10000 : ℝ)) *
        ((1 / 20 : ℝ) - ((1 / 20 : ℝ) + (2 / 25 : ℝ)) / 2) - binaryEntropy (77 / 1000 : ℝ) +
        binaryEntropy δ₁ + binaryEntropy δ₂ ≤ (5058641793 / 5000000000 : ℝ) := by
      have hm := hb_1781_10000.2
      have hs := hpb_1781_10000.1
      have hx := hb_77_1000.1
      have h1 := hd1_bounds.2
      have h2 := hd2_bounds.2
      unfold δ₂ at *
      nlinarith
    have hqx := div_le_2C2_pos hnum (by norm_num)
    linarith
  · have hca : binaryConv (1 / 10 : ℝ) δ₂ = (51 / 250 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcm : binaryConv (((1 / 20 : ℝ) + (2 / 25 : ℝ)) / 2) δ₂ = (1781 / 10000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx1 : binaryConv (2 / 25 : ℝ) δ₁ = (263 / 2500 : ℝ) := by unfold binaryConv δ₁; norm_num
    rw [hca, hcm, hcx1]
    have hq0 := div_le_2C2_pos C1_bounds.2 (by norm_num)
    have hqa := div_le_2C2_pos (by linarith [hb_51_250.2, hd2_bounds.1] : binaryEntropy (51 / 250 : ℝ) - binaryEntropy δ₂ ≤ (172421 / 1000000 : ℝ)) (by norm_num)
    have hnum : binaryEntropy (1781 / 10000 : ℝ) + (1 - 2 * δ₂) * log2 ((1 - (1781 / 10000 : ℝ)) / (1781 / 10000 : ℝ)) *
        ((2 / 25 : ℝ) - ((1 / 20 : ℝ) + (2 / 25 : ℝ)) / 2) - binaryEntropy (263 / 2500 : ℝ) +
        binaryEntropy δ₁ + binaryEntropy δ₂ ≤ (9669616747 / 10000000000 : ℝ) := by
      have hm := hb_1781_10000.2
      have hs := hpb_1781_10000.2
      have hx := hb_263_2500.1
      have h1 := hd1_bounds.2
      have h2 := hd2_bounds.2
      unfold δ₂ at *
      nlinarith
    have hqx := div_le_2C2_pos hnum (by norm_num)
    linarith

private lemma strip_5 {a x₃ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (hx0 : (2 / 25 : ℝ) ≤ x₃) (hx1 : x₃ ≤ (3 / 25 : ℝ)) :
    min (B1 a x₃) (B2A a x₃) ≤ 2035 / 1000 := by
  refine strip_cert_line0 C1_pos C2_pos mgl_ratio_le (x0 := (2 / 25 : ℝ)) (x1 := (3 / 25 : ℝ))
    (ac := (13 / 100 : ℝ)) (U := 2035 / 1000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ha0 ha1 hx0 hx1
  · unfold B1 B1_a B1_x η₁
    have hca : binaryConv (13 / 100 : ℝ) δ₂ = (1131 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx : binaryConv (3 / 25 : ℝ) δ₂ = (547 / 2500 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hca, hcx]
    have h1 := div_le_C1_pos (by linarith [hb_13_100.1] : 1 - binaryEntropy (13 / 100 : ℝ) ≤ (442563 / 1000000 : ℝ)) (by norm_num)
    have h2 := div_ge_2C2_pos (by linarith [hb_1131_5000.2] : (228671 / 1000000 : ℝ) ≤ 1 - binaryEntropy (1131 / 5000 : ℝ)) (by norm_num)
    have h3 := div_ge_2C2_pos (by linarith [hb_547_2500.2] : (60507 / 250000 : ℝ) ≤ 1 - binaryEntropy (547 / 2500 : ℝ)) (by norm_num)
    linarith [show -(1 - binaryEntropy (547 / 2500 : ℝ)) / (2 * C₂) = -((1 - binaryEntropy (547 / 2500 : ℝ)) / (2 * C₂)) by ring]
  · have hca : binaryConv (13 / 100 : ℝ) δ₂ = (1131 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcm : binaryConv (((2 / 25 : ℝ) + (3 / 25 : ℝ)) / 2) δ₂ = (51 / 250 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx0 : binaryConv (2 / 25 : ℝ) δ₁ = (263 / 2500 : ℝ) := by unfold binaryConv δ₁; norm_num
    rw [hca, hcm, hcx0]
    have hq0 := div_le_2C2_pos C1_bounds.2 (by norm_num)
    have hqa := div_le_2C2_pos (by linarith [hb_1131_5000.2, hd2_bounds.1] : binaryEntropy (1131 / 5000 : ℝ) - binaryEntropy δ₂ ≤ (53473 / 250000 : ℝ)) (by norm_num)
    have hnum : binaryEntropy (51 / 250 : ℝ) + (1 - 2 * δ₂) * log2 ((1 - (51 / 250 : ℝ)) / (51 / 250 : ℝ)) *
        ((2 / 25 : ℝ) - ((2 / 25 : ℝ) + (3 / 25 : ℝ)) / 2) - binaryEntropy (263 / 2500 : ℝ) +
        binaryEntropy δ₁ + binaryEntropy δ₂ ≤ (2418389637 / 2500000000 : ℝ) := by
      have hm := hb_51_250.2
      have hs := hpb_51_250.1
      have hx := hb_263_2500.1
      have h1 := hd1_bounds.2
      have h2 := hd2_bounds.2
      unfold δ₂ at *
      nlinarith
    have hqx := div_le_2C2_pos hnum (by norm_num)
    linarith
  · have hca : binaryConv (13 / 100 : ℝ) δ₂ = (1131 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcm : binaryConv (((2 / 25 : ℝ) + (3 / 25 : ℝ)) / 2) δ₂ = (51 / 250 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx1 : binaryConv (3 / 25 : ℝ) δ₁ = (357 / 2500 : ℝ) := by unfold binaryConv δ₁; norm_num
    rw [hca, hcm, hcx1]
    have hq0 := div_le_2C2_pos C1_bounds.2 (by norm_num)
    have hqa := div_le_2C2_pos (by linarith [hb_1131_5000.2, hd2_bounds.1] : binaryEntropy (1131 / 5000 : ℝ) - binaryEntropy δ₂ ≤ (53473 / 250000 : ℝ)) (by norm_num)
    have hnum : binaryEntropy (51 / 250 : ℝ) + (1 - 2 * δ₂) * log2 ((1 - (51 / 250 : ℝ)) / (51 / 250 : ℝ)) *
        ((3 / 25 : ℝ) - ((2 / 25 : ℝ) + (3 / 25 : ℝ)) / 2) - binaryEntropy (357 / 2500 : ℝ) +
        binaryEntropy δ₁ + binaryEntropy δ₂ ≤ (2298092937 / 2500000000 : ℝ) := by
      have hm := hb_51_250.2
      have hs := hpb_51_250.2
      have hx := hb_357_2500.1
      have h1 := hd1_bounds.2
      have h2 := hd2_bounds.2
      unfold δ₂ at *
      nlinarith
    have hqx := div_le_2C2_pos hnum (by norm_num)
    linarith

private lemma strip_6 {a x₃ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (hx0 : (3 / 25 : ℝ) ≤ x₃) (hx1 : x₃ ≤ (17 / 100 : ℝ)) :
    min (B1 a x₃) (B2A a x₃) ≤ 2035 / 1000 := by
  refine strip_cert_line0 C1_pos C2_pos mgl_ratio_le (x0 := (3 / 25 : ℝ)) (x1 := (17 / 100 : ℝ))
    (ac := (17 / 100 : ℝ)) (U := 2035 / 1000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ha0 ha1 hx0 hx1
  · unfold B1 B1_a B1_x η₁
    have hca : binaryConv (17 / 100 : ℝ) δ₂ = (1279 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hca]
    have h1 := div_le_C1_pos (by linarith [hb_17_100.1] : 1 - binaryEntropy (17 / 100 : ℝ) ≤ (342297 / 1000000 : ℝ)) (by norm_num)
    have h2 := div_ge_2C2_pos (by linarith [hb_1279_5000.2] : (179657 / 1000000 : ℝ) ≤ 1 - binaryEntropy (1279 / 5000 : ℝ)) (by norm_num)
    have h3 := div_ge_2C2_pos (by linarith [hb_1279_5000.2] : (179657 / 1000000 : ℝ) ≤ 1 - binaryEntropy (1279 / 5000 : ℝ)) (by norm_num)
    linarith [show -(1 - binaryEntropy (1279 / 5000 : ℝ)) / (2 * C₂) = -((1 - binaryEntropy (1279 / 5000 : ℝ)) / (2 * C₂)) by ring]
  · have hca : binaryConv (17 / 100 : ℝ) δ₂ = (1279 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcm : binaryConv (((3 / 25 : ℝ) + (17 / 100 : ℝ)) / 2) δ₂ = (2373 / 10000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx0 : binaryConv (3 / 25 : ℝ) δ₁ = (357 / 2500 : ℝ) := by unfold binaryConv δ₁; norm_num
    rw [hca, hcm, hcx0]
    have hq0 := div_le_2C2_pos C1_bounds.2 (by norm_num)
    have hqa := div_le_2C2_pos (by linarith [hb_1279_5000.2, hd2_bounds.1] : binaryEntropy (1279 / 5000 : ℝ) - binaryEntropy δ₂ ≤ (131453 / 500000 : ℝ)) (by norm_num)
    have hnum : binaryEntropy (2373 / 10000 : ℝ) + (1 - 2 * δ₂) * log2 ((1 - (2373 / 10000 : ℝ)) / (2373 / 10000 : ℝ)) *
        ((3 / 25 : ℝ) - ((3 / 25 : ℝ) + (17 / 100 : ℝ)) / 2) - binaryEntropy (357 / 2500 : ℝ) +
        binaryEntropy δ₁ + binaryEntropy δ₂ ≤ (919670563 / 1000000000 : ℝ) := by
      have hm := hb_2373_10000.2
      have hs := hpb_2373_10000.1
      have hx := hb_357_2500.1
      have h1 := hd1_bounds.2
      have h2 := hd2_bounds.2
      unfold δ₂ at *
      nlinarith
    have hqx := div_le_2C2_pos hnum (by norm_num)
    linarith
  · have hca : binaryConv (17 / 100 : ℝ) δ₂ = (1279 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcm : binaryConv (((3 / 25 : ℝ) + (17 / 100 : ℝ)) / 2) δ₂ = (2373 / 10000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx1 : binaryConv (17 / 100 : ℝ) δ₁ = (949 / 5000 : ℝ) := by unfold binaryConv δ₁; norm_num
    rw [hca, hcm, hcx1]
    have hq0 := div_le_2C2_pos C1_bounds.2 (by norm_num)
    have hqa := div_le_2C2_pos (by linarith [hb_1279_5000.2, hd2_bounds.1] : binaryEntropy (1279 / 5000 : ℝ) - binaryEntropy δ₂ ≤ (131453 / 500000 : ℝ)) (by norm_num)
    have hnum : binaryEntropy (2373 / 10000 : ℝ) + (1 - 2 * δ₂) * log2 ((1 - (2373 / 10000 : ℝ)) / (2373 / 10000 : ℝ)) *
        ((17 / 100 : ℝ) - ((3 / 25 : ℝ) + (17 / 100 : ℝ)) / 2) - binaryEntropy (949 / 5000 : ℝ) +
        binaryEntropy δ₁ + binaryEntropy δ₂ ≤ (348986197 / 400000000 : ℝ) := by
      have hm := hb_2373_10000.2
      have hs := hpb_2373_10000.2
      have hx := hb_949_5000.1
      have h1 := hd1_bounds.2
      have h2 := hd2_bounds.2
      unfold δ₂ at *
      nlinarith
    have hqx := div_le_2C2_pos hnum (by norm_num)
    linarith

private lemma strip_7 {a x₃ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (hx0 : (17 / 100 : ℝ) ≤ x₃) (hx1 : x₃ ≤ (23 / 100 : ℝ)) :
    min (B1 a x₃) (B2A a x₃) ≤ 2035 / 1000 := by
  refine strip_cert_line0 C1_pos C2_pos mgl_ratio_le (x0 := (17 / 100 : ℝ)) (x1 := (23 / 100 : ℝ))
    (ac := (21 / 100 : ℝ)) (U := 2035 / 1000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ha0 ha1 hx0 hx1
  · unfold B1 B1_a B1_x η₁
    have hca : binaryConv (21 / 100 : ℝ) δ₂ = (1427 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx : binaryConv (23 / 100 : ℝ) δ₂ = (1501 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hca, hcx]
    have h1 := div_le_C1_pos (by linarith [hb_21_100.1] : 1 - binaryEntropy (21 / 100 : ℝ) ≤ (129259 / 500000 : ℝ)) (by norm_num)
    have h2 := div_ge_2C2_pos (by linarith [hb_1427_5000.2] : (68647 / 500000 : ℝ) ≤ 1 - binaryEntropy (1427 / 5000 : ℝ)) (by norm_num)
    have h3 := div_ge_2C2_pos (by linarith [hb_1501_5000.2] : (118463 / 1000000 : ℝ) ≤ 1 - binaryEntropy (1501 / 5000 : ℝ)) (by norm_num)
    linarith [show -(1 - binaryEntropy (1501 / 5000 : ℝ)) / (2 * C₂) = -((1 - binaryEntropy (1501 / 5000 : ℝ)) / (2 * C₂)) by ring]
  · have hca : binaryConv (21 / 100 : ℝ) δ₂ = (1427 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcm : binaryConv (((17 / 100 : ℝ) + (23 / 100 : ℝ)) / 2) δ₂ = (139 / 500 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx0 : binaryConv (17 / 100 : ℝ) δ₁ = (949 / 5000 : ℝ) := by unfold binaryConv δ₁; norm_num
    rw [hca, hcm, hcx0]
    have hq0 := div_le_2C2_pos C1_bounds.2 (by norm_num)
    have hqa := div_le_2C2_pos (by linarith [hb_1427_5000.2, hd2_bounds.1] : binaryEntropy (1427 / 5000 : ℝ) - binaryEntropy δ₂ ≤ (305269 / 1000000 : ℝ)) (by norm_num)
    have hnum : binaryEntropy (139 / 500 : ℝ) + (1 - 2 * δ₂) * log2 ((1 - (139 / 500 : ℝ)) / (139 / 500 : ℝ)) *
        ((17 / 100 : ℝ) - ((17 / 100 : ℝ) + (23 / 100 : ℝ)) / 2) - binaryEntropy (949 / 5000 : ℝ) +
        binaryEntropy δ₁ + binaryEntropy δ₂ ≤ (68197387 / 78125000 : ℝ) := by
      have hm := hb_139_500.2
      have hs := hpb_139_500.1
      have hx := hb_949_5000.1
      have h1 := hd1_bounds.2
      have h2 := hd2_bounds.2
      unfold δ₂ at *
      nlinarith
    have hqx := div_le_2C2_pos hnum (by norm_num)
    linarith
  · have hca : binaryConv (21 / 100 : ℝ) δ₂ = (1427 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcm : binaryConv (((17 / 100 : ℝ) + (23 / 100 : ℝ)) / 2) δ₂ = (139 / 500 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx1 : binaryConv (23 / 100 : ℝ) δ₁ = (1231 / 5000 : ℝ) := by unfold binaryConv δ₁; norm_num
    rw [hca, hcm, hcx1]
    have hq0 := div_le_2C2_pos C1_bounds.2 (by norm_num)
    have hqa := div_le_2C2_pos (by linarith [hb_1427_5000.2, hd2_bounds.1] : binaryEntropy (1427 / 5000 : ℝ) - binaryEntropy δ₂ ≤ (305269 / 1000000 : ℝ)) (by norm_num)
    have hnum : binaryEntropy (139 / 500 : ℝ) + (1 - 2 * δ₂) * log2 ((1 - (139 / 500 : ℝ)) / (139 / 500 : ℝ)) *
        ((23 / 100 : ℝ) - ((17 / 100 : ℝ) + (23 / 100 : ℝ)) / 2) - binaryEntropy (1231 / 5000 : ℝ) +
        binaryEntropy δ₁ + binaryEntropy δ₂ ≤ (1037394419 / 1250000000 : ℝ) := by
      have hm := hb_139_500.2
      have hs := hpb_139_500.2
      have hx := hb_1231_5000.1
      have h1 := hd1_bounds.2
      have h2 := hd2_bounds.2
      unfold δ₂ at *
      nlinarith
    have hqx := div_le_2C2_pos hnum (by norm_num)
    linarith

private lemma strip_8 {a x₃ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (hx0 : (23 / 100 : ℝ) ≤ x₃) (hx1 : x₃ ≤ (3 / 10 : ℝ)) :
    min (B1 a x₃) (B2A a x₃) ≤ 2035 / 1000 := by
  refine strip_cert_line0 C1_pos C2_pos mgl_ratio_le (x0 := (23 / 100 : ℝ)) (x1 := (3 / 10 : ℝ))
    (ac := (27 / 100 : ℝ)) (U := 2035 / 1000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ha0 ha1 hx0 hx1
  · unfold B1 B1_a B1_x η₁
    have hca : binaryConv (27 / 100 : ℝ) δ₂ = (1649 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx : binaryConv (3 / 10 : ℝ) δ₂ = (44 / 125 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hca, hcx]
    have h1 := div_le_C1_pos (by linarith [hb_27_100.1] : 1 - binaryEntropy (27 / 100 : ℝ) ≤ (158537 / 1000000 : ℝ)) (by norm_num)
    have h2 := div_ge_2C2_pos (by linarith [hb_1649_5000.2] : (21319 / 250000 : ℝ) ≤ 1 - binaryEntropy (1649 / 5000 : ℝ)) (by norm_num)
    have h3 := div_ge_2C2_pos (by linarith [hb_44_125.2] : (64157 / 1000000 : ℝ) ≤ 1 - binaryEntropy (44 / 125 : ℝ)) (by norm_num)
    linarith [show -(1 - binaryEntropy (44 / 125 : ℝ)) / (2 * C₂) = -((1 - binaryEntropy (44 / 125 : ℝ)) / (2 * C₂)) by ring]
  · have hca : binaryConv (27 / 100 : ℝ) δ₂ = (1649 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcm : binaryConv (((23 / 100 : ℝ) + (3 / 10 : ℝ)) / 2) δ₂ = (3261 / 10000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx0 : binaryConv (23 / 100 : ℝ) δ₁ = (1231 / 5000 : ℝ) := by unfold binaryConv δ₁; norm_num
    rw [hca, hcm, hcx0]
    have hq0 := div_le_2C2_pos C1_bounds.2 (by norm_num)
    have hqa := div_le_2C2_pos (by linarith [hb_1649_5000.2, hd2_bounds.1] : binaryEntropy (1649 / 5000 : ℝ) - binaryEntropy δ₂ ≤ (357287 / 1000000 : ℝ)) (by norm_num)
    have hnum : binaryEntropy (3261 / 10000 : ℝ) + (1 - 2 * δ₂) * log2 ((1 - (3261 / 10000 : ℝ)) / (3261 / 10000 : ℝ)) *
        ((23 / 100 : ℝ) - ((23 / 100 : ℝ) + (3 / 10 : ℝ)) / 2) - binaryEntropy (1231 / 5000 : ℝ) +
        binaryEntropy δ₁ + binaryEntropy δ₂ ≤ (8304060279 / 10000000000 : ℝ) := by
      have hm := hb_3261_10000.2
      have hs := hpb_3261_10000.1
      have hx := hb_1231_5000.1
      have h1 := hd1_bounds.2
      have h2 := hd2_bounds.2
      unfold δ₂ at *
      nlinarith
    have hqx := div_le_2C2_pos hnum (by norm_num)
    linarith
  · have hca : binaryConv (27 / 100 : ℝ) δ₂ = (1649 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcm : binaryConv (((23 / 100 : ℝ) + (3 / 10 : ℝ)) / 2) δ₂ = (3261 / 10000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx1 : binaryConv (3 / 10 : ℝ) δ₁ = (39 / 125 : ℝ) := by unfold binaryConv δ₁; norm_num
    rw [hca, hcm, hcx1]
    have hq0 := div_le_2C2_pos C1_bounds.2 (by norm_num)
    have hqa := div_le_2C2_pos (by linarith [hb_1649_5000.2, hd2_bounds.1] : binaryEntropy (1649 / 5000 : ℝ) - binaryEntropy δ₂ ≤ (357287 / 1000000 : ℝ)) (by norm_num)
    have hnum : binaryEntropy (3261 / 10000 : ℝ) + (1 - 2 * δ₂) * log2 ((1 - (3261 / 10000 : ℝ)) / (3261 / 10000 : ℝ)) *
        ((3 / 10 : ℝ) - ((23 / 100 : ℝ) + (3 / 10 : ℝ)) / 2) - binaryEntropy (39 / 125 : ℝ) +
        binaryEntropy δ₁ + binaryEntropy δ₂ ≤ (7943820239 / 10000000000 : ℝ) := by
      have hm := hb_3261_10000.2
      have hs := hpb_3261_10000.2
      have hx := hb_39_125.1
      have h1 := hd1_bounds.2
      have h2 := hd2_bounds.2
      unfold δ₂ at *
      nlinarith
    have hqx := div_le_2C2_pos hnum (by norm_num)
    linarith

private lemma strip_9 {a x₃ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (hx0 : (3 / 10 : ℝ) ≤ x₃) (hx1 : x₃ ≤ (37 / 100 : ℝ)) :
    min (B1 a x₃) (B2A a x₃) ≤ 2035 / 1000 := by
  refine strip_cert_line0 C1_pos C2_pos mgl_ratio_le (x0 := (3 / 10 : ℝ)) (x1 := (37 / 100 : ℝ))
    (ac := (8 / 25 : ℝ)) (U := 2035 / 1000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ha0 ha1 hx0 hx1
  · unfold B1 B1_a B1_x η₁
    have hca : binaryConv (8 / 25 : ℝ) δ₂ = (917 / 2500 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx : binaryConv (37 / 100 : ℝ) δ₂ = (2019 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hca, hcx]
    have h1 := div_le_C1_pos (by linarith [hb_8_25.1] : 1 - binaryEntropy (8 / 25 : ℝ) ≤ (4781 / 50000 : ℝ)) (by norm_num)
    have h2 := div_ge_2C2_pos (by linarith [hb_917_2500.2] : (10363 / 200000 : ℝ) ≤ 1 - binaryEntropy (917 / 2500 : ℝ)) (by norm_num)
    have h3 := div_ge_2C2_pos (by linarith [hb_2019_5000.2] : (6717 / 250000 : ℝ) ≤ 1 - binaryEntropy (2019 / 5000 : ℝ)) (by norm_num)
    linarith [show -(1 - binaryEntropy (2019 / 5000 : ℝ)) / (2 * C₂) = -((1 - binaryEntropy (2019 / 5000 : ℝ)) / (2 * C₂)) by ring]
  · have hca : binaryConv (8 / 25 : ℝ) δ₂ = (917 / 2500 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcm : binaryConv (((3 / 10 : ℝ) + (37 / 100 : ℝ)) / 2) δ₂ = (3779 / 10000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx0 : binaryConv (3 / 10 : ℝ) δ₁ = (39 / 125 : ℝ) := by unfold binaryConv δ₁; norm_num
    rw [hca, hcm, hcx0]
    have hq0 := div_le_2C2_pos C1_bounds.2 (by norm_num)
    have hqa := div_le_2C2_pos (by linarith [hb_917_2500.2, hd2_bounds.1] : binaryEntropy (917 / 2500 : ℝ) - binaryEntropy δ₂ ≤ (97687 / 250000 : ℝ)) (by norm_num)
    have hnum : binaryEntropy (3779 / 10000 : ℝ) + (1 - 2 * δ₂) * log2 ((1 - (3779 / 10000 : ℝ)) / (3779 / 10000 : ℝ)) *
        ((3 / 10 : ℝ) - ((3 / 10 : ℝ) + (37 / 100 : ℝ)) / 2) - binaryEntropy (39 / 125 : ℝ) +
        binaryEntropy δ₁ + binaryEntropy δ₂ ≤ (7942862481 / 10000000000 : ℝ) := by
      have hm := hb_3779_10000.2
      have hs := hpb_3779_10000.1
      have hx := hb_39_125.1
      have h1 := hd1_bounds.2
      have h2 := hd2_bounds.2
      unfold δ₂ at *
      nlinarith
    have hqx := div_le_2C2_pos hnum (by norm_num)
    linarith
  · have hca : binaryConv (8 / 25 : ℝ) δ₂ = (917 / 2500 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcm : binaryConv (((3 / 10 : ℝ) + (37 / 100 : ℝ)) / 2) δ₂ = (3779 / 10000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx1 : binaryConv (37 / 100 : ℝ) δ₁ = (1889 / 5000 : ℝ) := by unfold binaryConv δ₁; norm_num
    rw [hca, hcm, hcx1]
    have hq0 := div_le_2C2_pos C1_bounds.2 (by norm_num)
    have hqa := div_le_2C2_pos (by linarith [hb_917_2500.2, hd2_bounds.1] : binaryEntropy (917 / 2500 : ℝ) - binaryEntropy δ₂ ≤ (97687 / 250000 : ℝ)) (by norm_num)
    have hnum : binaryEntropy (3779 / 10000 : ℝ) + (1 - 2 * δ₂) * log2 ((1 - (3779 / 10000 : ℝ)) / (3779 / 10000 : ℝ)) *
        ((37 / 100 : ℝ) - ((3 / 10 : ℝ) + (37 / 100 : ℝ)) / 2) - binaryEntropy (1889 / 5000 : ℝ) +
        binaryEntropy δ₁ + binaryEntropy δ₂ ≤ (963167287 / 1250000000 : ℝ) := by
      have hm := hb_3779_10000.2
      have hs := hpb_3779_10000.2
      have hx := hb_1889_5000.1
      have h1 := hd1_bounds.2
      have h2 := hd2_bounds.2
      unfold δ₂ at *
      nlinarith
    have hqx := div_le_2C2_pos hnum (by norm_num)
    linarith

private lemma strip_10 {a x₃ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (hx0 : (37 / 100 : ℝ) ≤ x₃) (hx1 : x₃ ≤ (11 / 25 : ℝ)) :
    min (B1 a x₃) (B2A a x₃) ≤ 2035 / 1000 := by
  refine strip_cert_line0 C1_pos C2_pos mgl_ratio_le (x0 := (37 / 100 : ℝ)) (x1 := (11 / 25 : ℝ))
    (ac := (9 / 25 : ℝ)) (U := 2035 / 1000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ha0 ha1 hx0 hx1
  · unfold B1 B1_a B1_x η₁
    have hca : binaryConv (9 / 25 : ℝ) δ₂ = (991 / 2500 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx : binaryConv (11 / 25 : ℝ) δ₂ = (1139 / 2500 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hca, hcx]
    have h1 := div_le_C1_pos (by linarith [hb_9_25.1] : 1 - binaryEntropy (9 / 25 : ℝ) ≤ (28659 / 500000 : ℝ)) (by norm_num)
    have h2 := div_ge_2C2_pos (by linarith [hb_991_2500.2] : (31193 / 1000000 : ℝ) ≤ 1 - binaryEntropy (991 / 2500 : ℝ)) (by norm_num)
    have h3 := div_ge_2C2_pos (by linarith [hb_1139_2500.2] : (2847 / 500000 : ℝ) ≤ 1 - binaryEntropy (1139 / 2500 : ℝ)) (by norm_num)
    linarith [show -(1 - binaryEntropy (1139 / 2500 : ℝ)) / (2 * C₂) = -((1 - binaryEntropy (1139 / 2500 : ℝ)) / (2 * C₂)) by ring]
  · have hca : binaryConv (9 / 25 : ℝ) δ₂ = (991 / 2500 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcm : binaryConv (((37 / 100 : ℝ) + (11 / 25 : ℝ)) / 2) δ₂ = (4297 / 10000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx0 : binaryConv (37 / 100 : ℝ) δ₁ = (1889 / 5000 : ℝ) := by unfold binaryConv δ₁; norm_num
    rw [hca, hcm, hcx0]
    have hq0 := div_le_2C2_pos C1_bounds.2 (by norm_num)
    have hqa := div_le_2C2_pos (by linarith [hb_991_2500.2, hd2_bounds.1] : binaryEntropy (991 / 2500 : ℝ) - binaryEntropy δ₂ ≤ (41137 / 100000 : ℝ)) (by norm_num)
    have hnum : binaryEntropy (4297 / 10000 : ℝ) + (1 - 2 * δ₂) * log2 ((1 - (4297 / 10000 : ℝ)) / (4297 / 10000 : ℝ)) *
        ((37 / 100 : ℝ) - ((37 / 100 : ℝ) + (11 / 25 : ℝ)) / 2) - binaryEntropy (1889 / 5000 : ℝ) +
        binaryEntropy δ₁ + binaryEntropy δ₂ ≤ (7704777249 / 10000000000 : ℝ) := by
      have hm := hb_4297_10000.2
      have hs := hpb_4297_10000.1
      have hx := hb_1889_5000.1
      have h1 := hd1_bounds.2
      have h2 := hd2_bounds.2
      unfold δ₂ at *
      nlinarith
    have hqx := div_le_2C2_pos hnum (by norm_num)
    linarith
  · have hca : binaryConv (9 / 25 : ℝ) δ₂ = (991 / 2500 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcm : binaryConv (((37 / 100 : ℝ) + (11 / 25 : ℝ)) / 2) δ₂ = (4297 / 10000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx1 : binaryConv (11 / 25 : ℝ) δ₁ = (1109 / 2500 : ℝ) := by unfold binaryConv δ₁; norm_num
    rw [hca, hcm, hcx1]
    have hq0 := div_le_2C2_pos C1_bounds.2 (by norm_num)
    have hqa := div_le_2C2_pos (by linarith [hb_991_2500.2, hd2_bounds.1] : binaryEntropy (991 / 2500 : ℝ) - binaryEntropy δ₂ ≤ (41137 / 100000 : ℝ)) (by norm_num)
    have hnum : binaryEntropy (4297 / 10000 : ℝ) + (1 - 2 * δ₂) * log2 ((1 - (4297 / 10000 : ℝ)) / (4297 / 10000 : ℝ)) *
        ((11 / 25 : ℝ) - ((37 / 100 : ℝ) + (11 / 25 : ℝ)) / 2) - binaryEntropy (1109 / 2500 : ℝ) +
        binaryEntropy δ₁ + binaryEntropy δ₂ ≤ (7573033787 / 10000000000 : ℝ) := by
      have hm := hb_4297_10000.2
      have hs := hpb_4297_10000.2
      have hx := hb_1109_2500.1
      have h1 := hd1_bounds.2
      have h2 := hd2_bounds.2
      unfold δ₂ at *
      nlinarith
    have hqx := div_le_2C2_pos hnum (by norm_num)
    linarith

private lemma strip_11 {a x₃ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (hx0 : (11 / 25 : ℝ) ≤ x₃) (hx1 : x₃ ≤ (1 / 2 : ℝ)) :
    min (B1 a x₃) (B2A a x₃) ≤ 2035 / 1000 := by
  refine strip_cert_line0 C1_pos C2_pos mgl_ratio_le (x0 := (11 / 25 : ℝ)) (x1 := (1 / 2 : ℝ))
    (ac := (37 / 100 : ℝ)) (U := 2035 / 1000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ha0 ha1 hx0 hx1
  · unfold B1 B1_a B1_x η₁
    have hca : binaryConv (37 / 100 : ℝ) δ₂ = (2019 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx : binaryConv (1 / 2 : ℝ) δ₂ = (1 / 2 : ℝ) := by unfold binaryConv δ₂; norm_num
    rw [hca, hcx]
    have h1 := div_le_C1_pos (by linarith [hb_37_100.1] : 1 - binaryEntropy (37 / 100 : ℝ) ≤ (4933 / 100000 : ℝ)) (by norm_num)
    have h2 := div_ge_2C2_pos (by linarith [hb_2019_5000.2] : (6717 / 250000 : ℝ) ≤ 1 - binaryEntropy (2019 / 5000 : ℝ)) (by norm_num)
    have h3 := div_ge_2C2_pos (by linarith [(⟨by rw [binaryEntropy_half], by rw [binaryEntropy_half]⟩ : (1 : ℝ) ≤ binaryEntropy (1 / 2) ∧ binaryEntropy (1 / 2) ≤ 1).2] : (0 : ℝ) ≤ 1 - binaryEntropy (1 / 2 : ℝ)) (by norm_num)
    linarith [show -(1 - binaryEntropy (1 / 2 : ℝ)) / (2 * C₂) = -((1 - binaryEntropy (1 / 2 : ℝ)) / (2 * C₂)) by ring]
  · have hca : binaryConv (37 / 100 : ℝ) δ₂ = (2019 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcm : binaryConv (((11 / 25 : ℝ) + (1 / 2 : ℝ)) / 2) δ₂ = (2389 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx0 : binaryConv (11 / 25 : ℝ) δ₁ = (1109 / 2500 : ℝ) := by unfold binaryConv δ₁; norm_num
    rw [hca, hcm, hcx0]
    have hq0 := div_le_2C2_pos C1_bounds.2 (by norm_num)
    have hqa := div_le_2C2_pos (by linarith [hb_2019_5000.2, hd2_bounds.1] : binaryEntropy (2019 / 5000 : ℝ) - binaryEntropy δ₂ ≤ (83139 / 200000 : ℝ)) (by norm_num)
    have hnum : binaryEntropy (2389 / 5000 : ℝ) + (1 - 2 * δ₂) * log2 ((1 - (2389 / 5000 : ℝ)) / (2389 / 5000 : ℝ)) *
        ((11 / 25 : ℝ) - ((11 / 25 : ℝ) + (1 / 2 : ℝ)) / 2) - binaryEntropy (1109 / 2500 : ℝ) +
        binaryEntropy δ₁ + binaryEntropy δ₂ ≤ (1891912733 / 2500000000 : ℝ) := by
      have hm := hb_2389_5000.2
      have hs := hpb_2389_5000.1
      have hx := hb_1109_2500.1
      have h1 := hd1_bounds.2
      have h2 := hd2_bounds.2
      unfold δ₂ at *
      nlinarith
    have hqx := div_le_2C2_pos hnum (by norm_num)
    linarith
  · have hca : binaryConv (37 / 100 : ℝ) δ₂ = (2019 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcm : binaryConv (((11 / 25 : ℝ) + (1 / 2 : ℝ)) / 2) δ₂ = (2389 / 5000 : ℝ) := by unfold binaryConv δ₂; norm_num
    have hcx1 : binaryConv (1 / 2 : ℝ) δ₁ = (1 / 2 : ℝ) := by unfold binaryConv δ₁; norm_num
    rw [hca, hcm, hcx1]
    have hq0 := div_le_2C2_pos C1_bounds.2 (by norm_num)
    have hqa := div_le_2C2_pos (by linarith [hb_2019_5000.2, hd2_bounds.1] : binaryEntropy (2019 / 5000 : ℝ) - binaryEntropy δ₂ ≤ (83139 / 200000 : ℝ)) (by norm_num)
    have hnum : binaryEntropy (2389 / 5000 : ℝ) + (1 - 2 * δ₂) * log2 ((1 - (2389 / 5000 : ℝ)) / (2389 / 5000 : ℝ)) *
        ((1 / 2 : ℝ) - ((11 / 25 : ℝ) + (1 / 2 : ℝ)) / 2) - binaryEntropy (1 / 2 : ℝ) +
        binaryEntropy δ₁ + binaryEntropy δ₂ ≤ (3766289867 / 5000000000 : ℝ) := by
      have hm := hb_2389_5000.2
      have hs := hpb_2389_5000.2
      have hx := (⟨by rw [binaryEntropy_half], by rw [binaryEntropy_half]⟩ : (1 : ℝ) ≤ binaryEntropy (1 / 2) ∧ binaryEntropy (1 / 2) ≤ 1).1
      have h1 := hd1_bounds.2
      have h2 := hd2_bounds.2
      unfold δ₂ at *
      nlinarith
    have hqx := div_le_2C2_pos hnum (by norm_num)
    linarith

theorem min_B1_B2A_le {a x₃ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (hx0 : 0 ≤ x₃) (hx1 : x₃ ≤ 1 / 2) :
    min (B1 a x₃) (B2A a x₃) ≤ 2035 / 1000 := by
  if h0 : x₃ ≤ (1 / 100 : ℝ) then exact strip_0 ha0 ha1 (by linarith) h0
  else if h1 : x₃ ≤ (1 / 40 : ℝ) then exact strip_1 ha0 ha1 (by linarith) h1
  else if h2 : x₃ ≤ (7 / 200 : ℝ) then exact strip_2 ha0 ha1 (by linarith) h2
  else if h3 : x₃ ≤ (1 / 20 : ℝ) then exact strip_3 ha0 ha1 (by linarith) h3
  else if h4 : x₃ ≤ (2 / 25 : ℝ) then exact strip_4 ha0 ha1 (by linarith) h4
  else if h5 : x₃ ≤ (3 / 25 : ℝ) then exact strip_5 ha0 ha1 (by linarith) h5
  else if h6 : x₃ ≤ (17 / 100 : ℝ) then exact strip_6 ha0 ha1 (by linarith) h6
  else if h7 : x₃ ≤ (23 / 100 : ℝ) then exact strip_7 ha0 ha1 (by linarith) h7
  else if h8 : x₃ ≤ (3 / 10 : ℝ) then exact strip_8 ha0 ha1 (by linarith) h8
  else if h9 : x₃ ≤ (37 / 100 : ℝ) then exact strip_9 ha0 ha1 (by linarith) h9
  else if h10 : x₃ ≤ (11 / 25 : ℝ) then exact strip_10 ha0 ha1 (by linarith) h10
  else exact strip_11 ha0 ha1 (by linarith) hx1


end InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport
