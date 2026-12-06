import InfoTheory.Solutions.MacWithFeedbackSupport.SelectorBounds
import InfoTheory.Solutions.MacWithFeedbackSupport.RationalLog

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open Set

/-!
The dyadic rectangles certify the random selector's genie integrand at the weights
`(1954, 75199, 22847) / 100000`. Each entropy line comes from lower rational bounds
on two logarithms. The four comparisons per leaf are exact rational inequalities.
-/

private noncomputable def halfLine : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := 1 / 2) (u := 1) (v := 1)
    (by norm_num [Set.mem_Ioo])
    (by rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num]; simp [log2, Real.log_inv, (Real.log_pos one_lt_two).ne'])
    (by rw [show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num]; simp [log2, Real.log_inv, (Real.log_pos one_lt_two).ne'])

private theorem neg_log2_le {x q lo hi u : ℝ} (e : ℤ)
    (hq : 1 ≤ q) (hx : x = (2 : ℝ) ^ e * q) (hlo₀ : 0 ≤ lo) (hhi₀ : 0 ≤ hi)
    (hlo : lo * 0.6931471808 ≤ logPartial 12 q)
    (hhi : logPartial 12 q + logTail 12 q ≤ hi * 0.6931471803)
    (hu : -(e + lo) ≤ u) : -log2 x ≤ u :=
  (neg_le_neg (log2_mem_bounds 12 e hq hx hlo₀ hhi₀ hlo hhi).1).trans hu

private abbrev GenieBox := SelectorRectangle (22847 / 200000) (1954 / 100000) 0
  (75199 / 100000) (316 / 1000)

private noncomputable def line0 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (1 / 16)) (u := 4) (v := (9310943 / 100000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-4) (q := 1) (lo := 0) (hi := (1 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (15 / 8)) (lo := (90689057 / 100000000)) (hi := (45344531 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line1 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (1 / 32)) (u := 5) (v := (4580371 / 100000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-5) (q := 1) (lo := 0) (hi := (1 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (31 / 16)) (lo := (95419629 / 100000000)) (hi := (47709817 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line2 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (15 / 32)) (u := (109310943 / 100000000)) (v := (45626859 / 50000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-2) (q := (15 / 8)) (lo := (90689057 / 100000000)) (hi := (45344531 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (17 / 16)) (lo := (4373141 / 50000000)) (hi := (8746287 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line3 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (3 / 32)) (u := (42687969 / 12500000)) (v := (14201903 / 100000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-4) (q := (3 / 2)) (lo := (7312031 / 12500000)) (hi := (58496253 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (29 / 16)) (lo := (85798097 / 100000000)) (hi := (42899051 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line4 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (13 / 32)) (u := (129956031 / 100000000)) (v := (75207251 / 100000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-2) (q := (13 / 8)) (lo := (70043969 / 100000000)) (hi := (35021987 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (19 / 16)) (lo := (24792749 / 100000000)) (hi := (12396377 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line5 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (3 / 16)) (u := (30187969 / 12500000)) (v := (29956031 / 100000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-3) (q := (3 / 2)) (lo := (7312031 / 12500000)) (hi := (58496253 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (13 / 8)) (lo := (70043969 / 100000000)) (hi := (35021987 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line6 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (9 / 64)) (u := (141503751 / 50000000)) (v := (21864031 / 100000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-3) (q := (9 / 8)) (lo := (8496249 / 50000000)) (hi := (16992503 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (55 / 32)) (lo := (78135969 / 100000000)) (hi := (39067987 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line7 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (23 / 64)) (u := (147643807 / 100000000)) (v := (32122401 / 50000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-2) (q := (23 / 16)) (lo := (52356193 / 100000000)) (hi := (26178099 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (41 / 32)) (lo := (17877599 / 50000000)) (hi := (35755203 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line8 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (1 / 64)) (u := 6) (v := (227201 / 10000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-6) (q := 1) (lo := 0) (hi := (1 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (63 / 32)) (lo := (9772799 / 10000000)) (hi := (19545599 / 20000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line9 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (11 / 64)) (u := (254056841 / 100000000)) (v := (27207957 / 100000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-3) (q := (11 / 8)) (lo := (45943159 / 100000000)) (hi := (11485791 / 25000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (53 / 32)) (lo := (72792043 / 100000000)) (hi := (4549503 / 6250000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line10 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (21 / 64)) (u := (8038413 / 5000000)) (v := (57373527 / 100000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-2) (q := (21 / 16)) (lo := (1961587 / 5000000)) (hi := (7846349 / 20000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (43 / 32)) (lo := (42626473 / 100000000)) (hi := (21313239 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line11 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (5 / 128)) (u := (467807193 / 100000000)) (v := (718569 / 12500000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-5) (q := (5 / 4)) (lo := (32192807 / 100000000)) (hi := (8048203 / 25000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (123 / 64)) (lo := (11781431 / 12500000)) (hi := (94251453 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line12 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (41 / 256)) (u := (132122401 / 50000000)) (v := (12590359 / 50000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-3) (q := (41 / 32)) (lo := (17877599 / 50000000)) (hi := (35755203 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (215 / 128)) (lo := (37409641 / 50000000)) (hi := (74819287 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line13 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (87 / 256)) (u := (155705653 / 100000000)) (v := (59912059 / 100000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-2) (q := (87 / 64)) (lo := (44294347 / 100000000)) (hi := (2768397 / 6250000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (169 / 128)) (lo := (40087941 / 100000000)) (hi := (20043973 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line14 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (43 / 256)) (u := (257373527 / 100000000)) (v := (331613 / 1250000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-3) (q := (43 / 32)) (lo := (42626473 / 100000000)) (hi := (21313239 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (213 / 128)) (lo := (918387 / 1250000)) (hi := (14694193 / 20000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line15 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (85 / 256)) (u := (159060909 / 100000000)) (v := (58214751 / 100000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-2) (q := (85 / 64)) (lo := (40939091 / 100000000)) (hi := (5117387 / 12500000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (171 / 128)) (lo := (41785249 / 100000000)) (hi := (20892627 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line16 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (7 / 128)) (u := (41926451 / 10000000)) (v := (8113679 / 100000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-5) (q := (7 / 4)) (lo := (8073549 / 10000000)) (hi := (16147099 / 20000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (121 / 64)) (lo := (91886321 / 100000000)) (hi := (45943163 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line17 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (45 / 256)) (u := (250814693 / 100000000)) (v := (6972521 / 25000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-3) (q := (45 / 32)) (lo := (49185307 / 100000000)) (hi := (1537041 / 3125000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (211 / 128)) (lo := (18027479 / 25000000)) (hi := (72109921 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line18 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (83 / 256)) (u := (162496059 / 100000000)) (v := (2826859 / 5000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-2) (q := (83 / 64)) (lo := (37503941 / 100000000)) (hi := (18751973 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (173 / 128)) (lo := (2173141 / 5000000)) (hi := (1738513 / 4000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line19 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (47 / 256)) (u := (244541117 / 100000000)) (v := (29264089 / 100000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-3) (q := (47 / 32)) (lo := (55458883 / 100000000)) (hi := (6932361 / 12500000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (209 / 128)) (lo := (70735911 / 100000000)) (hi := (17683979 / 25000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line20 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (81 / 256)) (u := (83007501 / 50000000)) (v := (54878891 / 100000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-2) (q := (81 / 64)) (lo := (16992499 / 50000000)) (hi := (33985003 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (175 / 128)) (lo := (45121109 / 100000000)) (hi := (22560557 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line21 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (9 / 128)) (u := (191503751 / 50000000)) (v := (5259113 / 50000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-4) (q := (9 / 8)) (lo := (8496249 / 50000000)) (hi := (16992503 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (119 / 64)) (lo := (44740887 / 50000000)) (hi := (89481779 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line22 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (21 / 128)) (u := (13038413 / 5000000)) (v := (3231663 / 12500000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-3) (q := (21 / 16)) (lo := (1961587 / 5000000)) (hi := (7846349 / 20000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (107 / 64)) (lo := (9268337 / 12500000)) (hi := (74146701 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line23 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (43 / 128)) (u := (157373527 / 100000000)) (v := (59060909 / 100000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-2) (q := (43 / 32)) (lo := (42626473 / 100000000)) (hi := (21313239 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (85 / 64)) (lo := (40939091 / 100000000)) (hi := (5117387 / 12500000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line24 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (11 / 128)) (u := (354056841 / 100000000)) (v := (12963531 / 100000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-4) (q := (11 / 8)) (lo := (45943159 / 100000000)) (hi := (11485791 / 25000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (117 / 64)) (lo := (87036469 / 100000000)) (hi := (43518237 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line25 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (23 / 128)) (u := (247643807 / 100000000)) (v := (28575451 / 100000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-3) (q := (23 / 16)) (lo := (52356193 / 100000000)) (hi := (26178099 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (105 / 64)) (lo := (71424549 / 100000000)) (hi := (35712277 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line26 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (41 / 128)) (u := (82122401 / 50000000)) (v := (55705653 / 100000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-2) (q := (41 / 32)) (lo := (17877599 / 50000000)) (hi := (35755203 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (87 / 64)) (lo := (44294347 / 100000000)) (hi := (2768397 / 6250000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line27 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (7 / 64)) (u := (31926451 / 10000000)) (v := (16711001 / 100000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-4) (q := (7 / 4)) (lo := (8073549 / 10000000)) (hi := (16147099 / 20000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (57 / 32)) (lo := (83288999 / 100000000)) (hi := (20822251 / 25000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line28 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (13 / 64)) (u := (229956031 / 100000000)) (v := (8189367 / 25000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-3) (q := (13 / 8)) (lo := (70043969 / 100000000)) (hi := (35021987 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (51 / 32)) (lo := (16810633 / 25000000)) (hi := (67242537 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line29 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (19 / 64)) (u := (175207251 / 100000000)) (v := (50814693 / 100000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-2) (q := (19 / 16)) (lo := (24792749 / 100000000)) (hi := (12396377 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (45 / 32)) (lo := (49185307 / 100000000)) (hi := (1537041 / 3125000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line30 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (3 / 64)) (u := (55187969 / 12500000)) (v := (6926269 / 100000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-5) (q := (3 / 2)) (lo := (7312031 / 12500000)) (hi := (58496253 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (61 / 32)) (lo := (93073731 / 100000000)) (hi := (11634217 / 12500000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line31 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (25 / 128)) (u := (14725899 / 6250000)) (v := (626999 / 2000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-3) (q := (25 / 16)) (lo := (4024101 / 6250000)) (hi := (64385621 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (103 / 64)) (lo := (1373001 / 2000000)) (hi := (13730011 / 20000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line32 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (39 / 128)) (u := (171459781 / 100000000)) (v := (52426659 / 100000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-2) (q := (39 / 32)) (lo := (28540219 / 100000000)) (hi := (445941 / 1562500))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (89 / 64)) (lo := (47573341 / 100000000)) (hi := (23786673 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line33 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (27 / 128)) (u := (56127813 / 25000000)) (v := (17089427 / 50000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-3) (q := (27 / 16)) (lo := (18872187 / 25000000)) (hi := (75488753 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (101 / 64)) (lo := (32910573 / 50000000)) (hi := (65821151 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line34 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (37 / 128)) (u := (89527333 / 50000000)) (v := (24610269 / 50000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-2) (q := (37 / 32)) (lo := (10472667 / 50000000)) (hi := (20945339 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (91 / 64)) (lo := (25389731 / 50000000)) (hi := (50779467 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line35 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (15 / 64)) (u := (209310943 / 100000000)) (v := (19264509 / 50000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-3) (q := (15 / 8)) (lo := (90689057 / 100000000)) (hi := (45344531 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (49 / 32)) (lo := (30735491 / 50000000)) (hi := (61470987 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line36 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (17 / 64)) (u := (95626859 / 50000000)) (v := (44541117 / 100000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-2) (q := (17 / 16)) (lo := (4373141 / 50000000)) (hi := (8746287 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (47 / 32)) (lo := (55458883 / 100000000)) (hi := (6932361 / 12500000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line37 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (5 / 64)) (u := (367807193 / 100000000)) (v := (5867849 / 50000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-4) (q := (5 / 4)) (lo := (32192807 / 100000000)) (hi := (8048203 / 25000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (59 / 32)) (lo := (44132151 / 50000000)) (hi := (88264307 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line38 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (5 / 32)) (u := (267807193 / 100000000)) (v := (6127813 / 25000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-3) (q := (5 / 4)) (lo := (32192807 / 100000000)) (hi := (8048203 / 25000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (27 / 16)) (lo := (18872187 / 25000000)) (hi := (75488753 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line39 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (7 / 32)) (u := (21926451 / 10000000)) (v := (2225899 / 6250000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-3) (q := (7 / 4)) (lo := (8073549 / 10000000)) (hi := (16147099 / 20000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (25 / 16)) (lo := (4024101 / 6250000)) (hi := (64385621 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line40 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (3 / 8)) (u := (17687969 / 12500000)) (v := (67807193 / 100000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-2) (q := (3 / 2)) (lo := (7312031 / 12500000)) (hi := (58496253 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (5 / 4)) (lo := (32192807 / 100000000)) (hi := (8048203 / 25000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line41 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (7 / 16)) (u := (11926451 / 10000000)) (v := (41503751 / 50000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-2) (q := (7 / 4)) (lo := (8073549 / 10000000)) (hi := (16147099 / 20000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (9 / 8)) (lo := (8496249 / 50000000)) (hi := (16992503 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line42 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (5 / 16)) (u := (167807193 / 100000000)) (v := (54056841 / 100000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-2) (q := (5 / 4)) (lo := (32192807 / 100000000)) (hi := (8048203 / 25000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (11 / 8)) (lo := (45943159 / 100000000)) (hi := (11485791 / 25000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line43 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (11 / 32)) (u := (154056841 / 100000000)) (v := (3038413 / 5000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-2) (q := (11 / 8)) (lo := (45943159 / 100000000)) (hi := (11485791 / 25000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (21 / 16)) (lo := (1961587 / 5000000)) (hi := (7846349 / 20000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line44 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (9 / 32)) (u := (91503751 / 50000000)) (v := (47643807 / 100000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-2) (q := (9 / 8)) (lo := (8496249 / 50000000)) (hi := (16992503 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (23 / 16)) (lo := (52356193 / 100000000)) (hi := (26178099 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line45 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (1 / 8)) (u := 3) (v := (1926451 / 10000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-3) (q := 1) (lo := 0) (hi := (1 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-1) (q := (7 / 4)) (lo := (8073549 / 10000000)) (hi := (16147099 / 20000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line46 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (5 / 8)) (u := (67807193 / 100000000)) (v := (17687969 / 12500000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-1) (q := (5 / 4)) (lo := (32192807 / 100000000)) (hi := (8048203 / 25000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-2) (q := (3 / 2)) (lo := (7312031 / 12500000)) (hi := (58496253 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line47 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (9 / 16)) (u := (41503751 / 50000000)) (v := (11926451 / 10000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-1) (q := (9 / 8)) (lo := (8496249 / 50000000)) (hi := (16992503 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-2) (q := (7 / 4)) (lo := (8073549 / 10000000)) (hi := (16147099 / 20000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line48 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (11 / 16)) (u := (54056841 / 100000000)) (v := (167807193 / 100000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-1) (q := (11 / 8)) (lo := (45943159 / 100000000)) (hi := (11485791 / 25000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-2) (q := (5 / 4)) (lo := (32192807 / 100000000)) (hi := (8048203 / 25000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line49 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (7 / 8)) (u := (1926451 / 10000000)) (v := 3)
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-1) (q := (7 / 4)) (lo := (8073549 / 10000000)) (hi := (16147099 / 20000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-3) (q := 1) (lo := 0) (hi := (1 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line50 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (13 / 16)) (u := (29956031 / 100000000)) (v := (30187969 / 12500000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-1) (q := (13 / 8)) (lo := (70043969 / 100000000)) (hi := (35021987 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-3) (q := (3 / 2)) (lo := (7312031 / 12500000)) (hi := (58496253 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line51 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (15 / 16)) (u := (9310943 / 100000000)) (v := 4)
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-1) (q := (15 / 8)) (lo := (90689057 / 100000000)) (hi := (45344531 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-4) (q := 1) (lo := 0) (hi := (1 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line52 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (25 / 32)) (u := (2225899 / 6250000)) (v := (21926451 / 10000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-1) (q := (25 / 16)) (lo := (4024101 / 6250000)) (hi := (64385621 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-3) (q := (7 / 4)) (lo := (8073549 / 10000000)) (hi := (16147099 / 20000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line53 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (27 / 32)) (u := (6127813 / 25000000)) (v := (267807193 / 100000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-1) (q := (27 / 16)) (lo := (18872187 / 25000000)) (hi := (75488753 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-3) (q := (5 / 4)) (lo := (32192807 / 100000000)) (hi := (8048203 / 25000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line54 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (53 / 64)) (u := (27207957 / 100000000)) (v := (254056841 / 100000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-1) (q := (53 / 32)) (lo := (72792043 / 100000000)) (hi := (4549503 / 6250000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-3) (q := (11 / 8)) (lo := (45943159 / 100000000)) (hi := (11485791 / 25000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line55 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (55 / 64)) (u := (21864031 / 100000000)) (v := (141503751 / 50000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-1) (q := (55 / 32)) (lo := (78135969 / 100000000)) (hi := (39067987 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-3) (q := (9 / 8)) (lo := (8496249 / 50000000)) (hi := (16992503 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line56 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (29 / 32)) (u := (14201903 / 100000000)) (v := (42687969 / 12500000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-1) (q := (29 / 16)) (lo := (85798097 / 100000000)) (hi := (42899051 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-4) (q := (3 / 2)) (lo := (7312031 / 12500000)) (hi := (58496253 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line57 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (57 / 64)) (u := (16711001 / 100000000)) (v := (31926451 / 10000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-1) (q := (57 / 32)) (lo := (83288999 / 100000000)) (hi := (20822251 / 25000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-4) (q := (7 / 4)) (lo := (8073549 / 10000000)) (hi := (16147099 / 20000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line58 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (59 / 64)) (u := (5867849 / 50000000)) (v := (367807193 / 100000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-1) (q := (59 / 32)) (lo := (44132151 / 50000000)) (hi := (88264307 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-4) (q := (5 / 4)) (lo := (32192807 / 100000000)) (hi := (8048203 / 25000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line59 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (31 / 32)) (u := (4580371 / 100000000)) (v := 5)
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-1) (q := (31 / 16)) (lo := (95419629 / 100000000)) (hi := (47709817 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-5) (q := 1) (lo := 0) (hi := (1 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line60 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (61 / 64)) (u := (6926269 / 100000000)) (v := (55187969 / 12500000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-1) (q := (61 / 32)) (lo := (93073731 / 100000000)) (hi := (11634217 / 12500000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-5) (q := (3 / 2)) (lo := (7312031 / 12500000)) (hi := (58496253 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line61 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (63 / 64)) (u := (227201 / 10000000)) (v := 6)
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-1) (q := (63 / 32)) (lo := (9772799 / 10000000)) (hi := (19545599 / 20000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-6) (q := 1) (lo := 0) (hi := (1 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line62 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (117 / 128)) (u := (12963531 / 100000000)) (v := (354056841 / 100000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-1) (q := (117 / 64)) (lo := (87036469 / 100000000)) (hi := (43518237 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-4) (q := (11 / 8)) (lo := (45943159 / 100000000)) (hi := (11485791 / 25000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line63 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (119 / 128)) (u := (5259113 / 50000000)) (v := (191503751 / 50000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-1) (q := (119 / 64)) (lo := (44740887 / 50000000)) (hi := (89481779 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-4) (q := (9 / 8)) (lo := (8496249 / 50000000)) (hi := (16992503 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line64 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (121 / 128)) (u := (8113679 / 100000000)) (v := (41926451 / 10000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-1) (q := (121 / 64)) (lo := (91886321 / 100000000)) (hi := (45943163 / 50000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-5) (q := (7 / 4)) (lo := (8073549 / 10000000)) (hi := (16147099 / 20000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private noncomputable def line65 : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := (123 / 128)) (u := (718569 / 12500000)) (v := (467807193 / 100000000))
    (by norm_num [Set.mem_Ioo])
    (neg_log2_le (-1) (q := (123 / 64)) (lo := (11781431 / 12500000)) (hi := (94251453 / 100000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))
    (neg_log2_le (-5) (q := (5 / 4)) (lo := (32192807 / 100000000)) (hi := (8048203 / 25000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [logPartial, Finset.sum_range_succ])
      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))

private theorem leaf0 : GenieBox 0 (1 / 8) 0 (1 / 8) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line0, halfLine, halfLine, line1, line2⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line0, line1, line2,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf1 : GenieBox 0 (1 / 8) (1 / 8) (1 / 4) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line0, halfLine, halfLine, line3, line4⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line0, line3, line4,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf2 : GenieBox (1 / 8) (1 / 4) 0 (1 / 8) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line5, halfLine, halfLine, line1, line2⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line5, line1, line2,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf3 : GenieBox (1 / 8) (1 / 4) (1 / 8) (1 / 4) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line5, halfLine, halfLine, line3, line4⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line5, line3, line4,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf4 : GenieBox 0 (1 / 16) (1 / 4) (5 / 16) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line1, halfLine, halfLine, line6, line7⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line1, line6, line7,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf5 : GenieBox 0 (1 / 32) (5 / 16) (3 / 8) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line8, halfLine, halfLine, line9, line10⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line8, line9, line10,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf6 : GenieBox (1 / 32) (3 / 64) (5 / 16) (21 / 64) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line11, halfLine, halfLine, line12, line13⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line11, line12, line13,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf7 : GenieBox (1 / 32) (3 / 64) (21 / 64) (11 / 32) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line11, halfLine, halfLine, line14, line15⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line11, line14, line15,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf8 : GenieBox (3 / 64) (1 / 16) (5 / 16) (21 / 64) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line16, halfLine, halfLine, line12, line13⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line16, line12, line13,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf9 : GenieBox (3 / 64) (1 / 16) (21 / 64) (11 / 32) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line16, halfLine, halfLine, line14, line15⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line16, line14, line15,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf10 : GenieBox (1 / 32) (3 / 64) (11 / 32) (23 / 64) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line11, halfLine, halfLine, line17, line18⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line11, line17, line18,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf11 : GenieBox (1 / 32) (3 / 64) (23 / 64) (3 / 8) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line11, halfLine, halfLine, line19, line20⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line11, line19, line20,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf12 : GenieBox (3 / 64) (1 / 16) (11 / 32) (23 / 64) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line16, halfLine, halfLine, line17, line18⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line16, line17, line18,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf13 : GenieBox (3 / 64) (1 / 16) (23 / 64) (3 / 8) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line16, halfLine, halfLine, line19, line20⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line16, line19, line20,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf14 : GenieBox (1 / 16) (1 / 8) (1 / 4) (5 / 16) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line3, halfLine, halfLine, line6, line7⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line3, line6, line7,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf15 : GenieBox (1 / 16) (5 / 64) (5 / 16) (11 / 32) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line21, halfLine, halfLine, line22, line23⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line21, line22, line23,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf16 : GenieBox (5 / 64) (3 / 32) (5 / 16) (11 / 32) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line24, halfLine, halfLine, line22, line23⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line24, line22, line23,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf17 : GenieBox (1 / 16) (5 / 64) (11 / 32) (3 / 8) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line21, halfLine, halfLine, line25, line26⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line21, line25, line26,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf18 : GenieBox (5 / 64) (3 / 32) (11 / 32) (3 / 8) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line24, halfLine, halfLine, line25, line26⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line24, line25, line26,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf19 : GenieBox (3 / 32) (1 / 8) (5 / 16) (11 / 32) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line27, halfLine, halfLine, line22, line23⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line27, line22, line23,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf20 : GenieBox (3 / 32) (1 / 8) (11 / 32) (3 / 8) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line27, halfLine, halfLine, line25, line26⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line27, line25, line26,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf21 : GenieBox 0 (1 / 32) (3 / 8) (7 / 16) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line8, halfLine, halfLine, line28, line29⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line8, line28, line29,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf22 : GenieBox (1 / 32) (1 / 16) (3 / 8) (13 / 32) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line30, halfLine, halfLine, line31, line32⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line30, line31, line32,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf23 : GenieBox (1 / 32) (1 / 16) (13 / 32) (7 / 16) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line30, halfLine, halfLine, line33, line34⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line30, line33, line34,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf24 : GenieBox 0 (1 / 16) (7 / 16) (1 / 2) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line1, halfLine, halfLine, line35, line36⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line1, line35, line36,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf25 : GenieBox (1 / 16) (3 / 32) (3 / 8) (13 / 32) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line37, halfLine, halfLine, line31, line32⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line37, line31, line32,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf26 : GenieBox (1 / 16) (3 / 32) (13 / 32) (7 / 16) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line37, halfLine, halfLine, line33, line34⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line37, line33, line34,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf27 : GenieBox (3 / 32) (1 / 8) (3 / 8) (13 / 32) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line27, halfLine, halfLine, line31, line32⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line27, line31, line32,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf28 : GenieBox (3 / 32) (1 / 8) (13 / 32) (7 / 16) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line27, halfLine, halfLine, line33, line34⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line27, line33, line34,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf29 : GenieBox (1 / 16) (1 / 8) (7 / 16) (1 / 2) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line3, halfLine, halfLine, line35, line36⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line3, line35, line36,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf30 : GenieBox (1 / 8) (3 / 16) (1 / 4) (5 / 16) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line38, halfLine, halfLine, line6, line7⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line38, line6, line7,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf31 : GenieBox (1 / 8) (5 / 32) (5 / 16) (11 / 32) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line6, halfLine, halfLine, line22, line23⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line6, line22, line23,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf32 : GenieBox (1 / 8) (5 / 32) (11 / 32) (3 / 8) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line6, halfLine, halfLine, line25, line26⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line6, line25, line26,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf33 : GenieBox (5 / 32) (3 / 16) (5 / 16) (3 / 8) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line9, halfLine, halfLine, line9, line10⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line9, line9, line10,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf34 : GenieBox (3 / 16) (1 / 4) (1 / 4) (5 / 16) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line39, halfLine, halfLine, line6, line7⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line39, line6, line7,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf35 : GenieBox (3 / 16) (1 / 4) (5 / 16) (3 / 8) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line39, halfLine, halfLine, line9, line10⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line39, line9, line10,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf36 : GenieBox (1 / 8) (5 / 32) (3 / 8) (13 / 32) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line6, halfLine, halfLine, line31, line32⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line6, line31, line32,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf37 : GenieBox (1 / 8) (5 / 32) (13 / 32) (7 / 16) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line6, halfLine, halfLine, line33, line34⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line6, line33, line34,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf38 : GenieBox (5 / 32) (3 / 16) (3 / 8) (7 / 16) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line9, halfLine, halfLine, line28, line29⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line9, line28, line29,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf39 : GenieBox (1 / 8) (3 / 16) (7 / 16) (1 / 2) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line38, halfLine, halfLine, line35, line36⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line38, line35, line36,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf40 : GenieBox (3 / 16) (1 / 4) (3 / 8) (7 / 16) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line39, halfLine, halfLine, line28, line29⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line39, line28, line29,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf41 : GenieBox (3 / 16) (1 / 4) (7 / 16) (1 / 2) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line39, halfLine, halfLine, line35, line36⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line39, line35, line36,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf42 : GenieBox (1 / 4) (1 / 2) 0 (1 / 4) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line40, halfLine, halfLine, line0, line41⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line40, line0, line41,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf43 : GenieBox (1 / 4) (3 / 8) (1 / 4) (3 / 8) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line42, halfLine, halfLine, line38, line43⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line42, line38, line43,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf44 : GenieBox (1 / 4) (3 / 8) (3 / 8) (1 / 2) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line42, halfLine, halfLine, line39, line44⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line42, line39, line44,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf45 : GenieBox (3 / 8) (1 / 2) (1 / 4) (3 / 8) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line41, halfLine, halfLine, line38, line43⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line41, line38, line43,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf46 : GenieBox (3 / 8) (1 / 2) (3 / 8) (1 / 2) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line41, halfLine, halfLine, line39, line44⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line41, line39, line44,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf47 : GenieBox 0 (1 / 8) (1 / 2) (3 / 4) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line0, halfLine, halfLine, line42, line5⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line0, line42, line5,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf48 : GenieBox (1 / 8) (1 / 4) (1 / 2) (5 / 8) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line5, halfLine, halfLine, line44, line39⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line5, line44, line39,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf49 : GenieBox (1 / 8) (1 / 4) (5 / 8) (3 / 4) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line5, halfLine, halfLine, line43, line38⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line5, line43, line38,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf50 : GenieBox 0 (1 / 4) (3 / 4) 1 := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line45, halfLine, halfLine, line41, line0⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line45, line41, line0,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf51 : GenieBox (1 / 4) (3 / 8) (1 / 2) (5 / 8) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line42, halfLine, halfLine, line44, line39⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line42, line44, line39,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf52 : GenieBox (1 / 4) (3 / 8) (5 / 8) (3 / 4) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line42, halfLine, halfLine, line43, line38⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line42, line43, line38,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf53 : GenieBox (3 / 8) (1 / 2) (1 / 2) (5 / 8) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line41, halfLine, halfLine, line44, line39⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line41, line44, line39,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf54 : GenieBox (3 / 8) (1 / 2) (5 / 8) (3 / 4) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line41, halfLine, halfLine, line43, line38⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line41, line43, line38,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf55 : GenieBox (1 / 4) (1 / 2) (3 / 4) 1 := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line40, halfLine, halfLine, line41, line0⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line40, line41, line0,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf56 : GenieBox (1 / 2) (3 / 4) 0 (1 / 4) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line46, halfLine, halfLine, line0, line41⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line46, line0, line41,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf57 : GenieBox (1 / 2) (5 / 8) (1 / 4) (3 / 8) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line47, halfLine, halfLine, line38, line43⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line47, line38, line43,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf58 : GenieBox (1 / 2) (5 / 8) (3 / 8) (1 / 2) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line47, halfLine, halfLine, line39, line44⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line47, line39, line44,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf59 : GenieBox (5 / 8) (3 / 4) (1 / 4) (3 / 8) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line48, halfLine, halfLine, line38, line43⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line48, line38, line43,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf60 : GenieBox (5 / 8) (3 / 4) (3 / 8) (1 / 2) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line48, halfLine, halfLine, line39, line44⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line48, line39, line44,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf61 : GenieBox (3 / 4) 1 0 (1 / 4) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line49, halfLine, halfLine, line0, line41⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line49, line0, line41,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf62 : GenieBox (3 / 4) (7 / 8) (1 / 4) (3 / 8) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line50, halfLine, halfLine, line38, line43⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line50, line38, line43,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf63 : GenieBox (3 / 4) (7 / 8) (3 / 8) (1 / 2) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line50, halfLine, halfLine, line39, line44⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line50, line39, line44,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf64 : GenieBox (7 / 8) 1 (1 / 4) (1 / 2) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line51, halfLine, halfLine, line5, line42⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line51, line5, line42,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf65 : GenieBox (1 / 2) (5 / 8) (1 / 2) (5 / 8) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line47, halfLine, halfLine, line44, line39⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line47, line44, line39,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf66 : GenieBox (1 / 2) (5 / 8) (5 / 8) (3 / 4) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line47, halfLine, halfLine, line43, line38⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line47, line43, line38,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf67 : GenieBox (5 / 8) (3 / 4) (1 / 2) (5 / 8) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line48, halfLine, halfLine, line44, line39⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line48, line44, line39,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf68 : GenieBox (5 / 8) (3 / 4) (5 / 8) (3 / 4) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line48, halfLine, halfLine, line43, line38⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line48, line43, line38,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf69 : GenieBox (1 / 2) (3 / 4) (3 / 4) 1 := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line46, halfLine, halfLine, line41, line0⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line46, line41, line0,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf70 : GenieBox (3 / 4) (13 / 16) (1 / 2) (9 / 16) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line52, halfLine, halfLine, line36, line35⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line52, line36, line35,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf71 : GenieBox (3 / 4) (13 / 16) (9 / 16) (5 / 8) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line52, halfLine, halfLine, line29, line28⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line52, line29, line28,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf72 : GenieBox (13 / 16) (7 / 8) (1 / 2) (9 / 16) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line53, halfLine, halfLine, line36, line35⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line53, line36, line35,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf73 : GenieBox (13 / 16) (27 / 32) (9 / 16) (5 / 8) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line54, halfLine, halfLine, line29, line28⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line54, line29, line28,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf74 : GenieBox (27 / 32) (7 / 8) (9 / 16) (19 / 32) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line55, halfLine, halfLine, line34, line33⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line55, line34, line33,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf75 : GenieBox (27 / 32) (7 / 8) (19 / 32) (5 / 8) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line55, halfLine, halfLine, line32, line31⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line55, line32, line31,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf76 : GenieBox (3 / 4) (13 / 16) (5 / 8) (11 / 16) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line52, halfLine, halfLine, line10, line9⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line52, line10, line9,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf77 : GenieBox (3 / 4) (13 / 16) (11 / 16) (3 / 4) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line52, halfLine, halfLine, line7, line6⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line52, line7, line6,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf78 : GenieBox (13 / 16) (27 / 32) (5 / 8) (11 / 16) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line54, halfLine, halfLine, line10, line9⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line54, line10, line9,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf79 : GenieBox (27 / 32) (7 / 8) (5 / 8) (21 / 32) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line55, halfLine, halfLine, line26, line25⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line55, line26, line25,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf80 : GenieBox (27 / 32) (7 / 8) (21 / 32) (11 / 16) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line55, halfLine, halfLine, line23, line22⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line55, line23, line22,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf81 : GenieBox (13 / 16) (7 / 8) (11 / 16) (3 / 4) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line53, halfLine, halfLine, line7, line6⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line53, line7, line6,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf82 : GenieBox (7 / 8) (15 / 16) (1 / 2) (9 / 16) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line56, halfLine, halfLine, line36, line35⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line56, line36, line35,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf83 : GenieBox (7 / 8) (29 / 32) (9 / 16) (19 / 32) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line57, halfLine, halfLine, line34, line33⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line57, line34, line33,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf84 : GenieBox (7 / 8) (29 / 32) (19 / 32) (5 / 8) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line57, halfLine, halfLine, line32, line31⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line57, line32, line31,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf85 : GenieBox (29 / 32) (15 / 16) (9 / 16) (19 / 32) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line58, halfLine, halfLine, line34, line33⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line58, line34, line33,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf86 : GenieBox (29 / 32) (15 / 16) (19 / 32) (5 / 8) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line58, halfLine, halfLine, line32, line31⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line58, line32, line31,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf87 : GenieBox (15 / 16) 1 (1 / 2) (9 / 16) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line59, halfLine, halfLine, line36, line35⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line59, line36, line35,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf88 : GenieBox (15 / 16) (31 / 32) (9 / 16) (19 / 32) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line60, halfLine, halfLine, line34, line33⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line60, line34, line33,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf89 : GenieBox (15 / 16) (31 / 32) (19 / 32) (5 / 8) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line60, halfLine, halfLine, line32, line31⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line60, line32, line31,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf90 : GenieBox (31 / 32) 1 (9 / 16) (5 / 8) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line61, halfLine, halfLine, line29, line28⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line61, line29, line28,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf91 : GenieBox (7 / 8) (29 / 32) (5 / 8) (21 / 32) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line57, halfLine, halfLine, line26, line25⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line57, line26, line25,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf92 : GenieBox (7 / 8) (29 / 32) (21 / 32) (11 / 16) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line57, halfLine, halfLine, line23, line22⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line57, line23, line22,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf93 : GenieBox (29 / 32) (59 / 64) (5 / 8) (21 / 32) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line62, halfLine, halfLine, line26, line25⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line62, line26, line25,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf94 : GenieBox (59 / 64) (15 / 16) (5 / 8) (21 / 32) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line63, halfLine, halfLine, line26, line25⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line63, line26, line25,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf95 : GenieBox (29 / 32) (59 / 64) (21 / 32) (11 / 16) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line62, halfLine, halfLine, line23, line22⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line62, line23, line22,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf96 : GenieBox (59 / 64) (15 / 16) (21 / 32) (11 / 16) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line63, halfLine, halfLine, line23, line22⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line63, line23, line22,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf97 : GenieBox (7 / 8) (15 / 16) (11 / 16) (3 / 4) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line56, halfLine, halfLine, line7, line6⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line56, line7, line6,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf98 : GenieBox (15 / 16) (61 / 64) (5 / 8) (41 / 64) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line64, halfLine, halfLine, line20, line19⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line64, line20, line19,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf99 : GenieBox (15 / 16) (61 / 64) (41 / 64) (21 / 32) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line64, halfLine, halfLine, line18, line17⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line64, line18, line17,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf100 : GenieBox (61 / 64) (31 / 32) (5 / 8) (41 / 64) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line65, halfLine, halfLine, line20, line19⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line65, line20, line19,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf101 : GenieBox (61 / 64) (31 / 32) (41 / 64) (21 / 32) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line65, halfLine, halfLine, line18, line17⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line65, line18, line17,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf102 : GenieBox (15 / 16) (61 / 64) (21 / 32) (43 / 64) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line64, halfLine, halfLine, line15, line14⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line64, line15, line14,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf103 : GenieBox (15 / 16) (61 / 64) (43 / 64) (11 / 16) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line64, halfLine, halfLine, line13, line12⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line64, line13, line12,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf104 : GenieBox (61 / 64) (31 / 32) (21 / 32) (43 / 64) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line65, halfLine, halfLine, line15, line14⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line65, line15, line14,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf105 : GenieBox (61 / 64) (31 / 32) (43 / 64) (11 / 16) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line65, halfLine, halfLine, line13, line12⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line65, line13, line12,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf106 : GenieBox (31 / 32) 1 (5 / 8) (11 / 16) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line61, halfLine, halfLine, line10, line9⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line61, line10, line9,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf107 : GenieBox (15 / 16) 1 (11 / 16) (3 / 4) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line59, halfLine, halfLine, line7, line6⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line59, line7, line6,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf108 : GenieBox (3 / 4) (7 / 8) (3 / 4) (7 / 8) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line50, halfLine, halfLine, line4, line3⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line50, line4, line3,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf109 : GenieBox (3 / 4) (7 / 8) (7 / 8) 1 := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line50, halfLine, halfLine, line2, line1⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line50, line2, line1,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf110 : GenieBox (7 / 8) 1 (3 / 4) (7 / 8) := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line51, halfLine, halfLine, line4, line3⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line51, line4, line3,
    halfLine, EntropyUpper.of_log_bounds]

private theorem leaf111 : GenieBox (7 / 8) 1 (7 / 8) 1 := by
  intro a b ha hb haBox hbBox
  apply (show SelectorUpper from ⟨line51, halfLine, halfLine, line2, line1⟩).lt_of_corners
    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox
  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, line51, line2, line1,
    halfLine, EntropyUpper.of_log_bounds]

private theorem branch0 : GenieBox 0 (1 / 8) 0 (1 / 4) :=
  SelectorRectangle.split_second leaf0 leaf1

private theorem branch1 : GenieBox (1 / 8) (1 / 4) 0 (1 / 4) :=
  SelectorRectangle.split_second leaf2 leaf3

private theorem branch2 : GenieBox 0 (1 / 4) 0 (1 / 4) :=
  SelectorRectangle.split_first branch0 branch1

private theorem branch3 : GenieBox (1 / 32) (3 / 64) (5 / 16) (11 / 32) :=
  SelectorRectangle.split_second leaf6 leaf7

private theorem branch4 : GenieBox (3 / 64) (1 / 16) (5 / 16) (11 / 32) :=
  SelectorRectangle.split_second leaf8 leaf9

private theorem branch5 : GenieBox (1 / 32) (1 / 16) (5 / 16) (11 / 32) :=
  SelectorRectangle.split_first branch3 branch4

private theorem branch6 : GenieBox (1 / 32) (3 / 64) (11 / 32) (3 / 8) :=
  SelectorRectangle.split_second leaf10 leaf11

private theorem branch7 : GenieBox (3 / 64) (1 / 16) (11 / 32) (3 / 8) :=
  SelectorRectangle.split_second leaf12 leaf13

private theorem branch8 : GenieBox (1 / 32) (1 / 16) (11 / 32) (3 / 8) :=
  SelectorRectangle.split_first branch6 branch7

private theorem branch9 : GenieBox (1 / 32) (1 / 16) (5 / 16) (3 / 8) :=
  SelectorRectangle.split_second branch5 branch8

private theorem branch10 : GenieBox 0 (1 / 16) (5 / 16) (3 / 8) :=
  SelectorRectangle.split_first leaf5 branch9

private theorem branch11 : GenieBox 0 (1 / 16) (1 / 4) (3 / 8) :=
  SelectorRectangle.split_second leaf4 branch10

private theorem branch12 : GenieBox (1 / 16) (3 / 32) (5 / 16) (11 / 32) :=
  SelectorRectangle.split_first leaf15 leaf16

private theorem branch13 : GenieBox (1 / 16) (3 / 32) (11 / 32) (3 / 8) :=
  SelectorRectangle.split_first leaf17 leaf18

private theorem branch14 : GenieBox (1 / 16) (3 / 32) (5 / 16) (3 / 8) :=
  SelectorRectangle.split_second branch12 branch13

private theorem branch15 : GenieBox (3 / 32) (1 / 8) (5 / 16) (3 / 8) :=
  SelectorRectangle.split_second leaf19 leaf20

private theorem branch16 : GenieBox (1 / 16) (1 / 8) (5 / 16) (3 / 8) :=
  SelectorRectangle.split_first branch14 branch15

private theorem branch17 : GenieBox (1 / 16) (1 / 8) (1 / 4) (3 / 8) :=
  SelectorRectangle.split_second leaf14 branch16

private theorem branch18 : GenieBox 0 (1 / 8) (1 / 4) (3 / 8) :=
  SelectorRectangle.split_first branch11 branch17

private theorem branch19 : GenieBox (1 / 32) (1 / 16) (3 / 8) (7 / 16) :=
  SelectorRectangle.split_second leaf22 leaf23

private theorem branch20 : GenieBox 0 (1 / 16) (3 / 8) (7 / 16) :=
  SelectorRectangle.split_first leaf21 branch19

private theorem branch21 : GenieBox 0 (1 / 16) (3 / 8) (1 / 2) :=
  SelectorRectangle.split_second branch20 leaf24

private theorem branch22 : GenieBox (1 / 16) (3 / 32) (3 / 8) (7 / 16) :=
  SelectorRectangle.split_second leaf25 leaf26

private theorem branch23 : GenieBox (3 / 32) (1 / 8) (3 / 8) (7 / 16) :=
  SelectorRectangle.split_second leaf27 leaf28

private theorem branch24 : GenieBox (1 / 16) (1 / 8) (3 / 8) (7 / 16) :=
  SelectorRectangle.split_first branch22 branch23

private theorem branch25 : GenieBox (1 / 16) (1 / 8) (3 / 8) (1 / 2) :=
  SelectorRectangle.split_second branch24 leaf29

private theorem branch26 : GenieBox 0 (1 / 8) (3 / 8) (1 / 2) :=
  SelectorRectangle.split_first branch21 branch25

private theorem branch27 : GenieBox 0 (1 / 8) (1 / 4) (1 / 2) :=
  SelectorRectangle.split_second branch18 branch26

private theorem branch28 : GenieBox (1 / 8) (5 / 32) (5 / 16) (3 / 8) :=
  SelectorRectangle.split_second leaf31 leaf32

private theorem branch29 : GenieBox (1 / 8) (3 / 16) (5 / 16) (3 / 8) :=
  SelectorRectangle.split_first branch28 leaf33

private theorem branch30 : GenieBox (1 / 8) (3 / 16) (1 / 4) (3 / 8) :=
  SelectorRectangle.split_second leaf30 branch29

private theorem branch31 : GenieBox (3 / 16) (1 / 4) (1 / 4) (3 / 8) :=
  SelectorRectangle.split_second leaf34 leaf35

private theorem branch32 : GenieBox (1 / 8) (1 / 4) (1 / 4) (3 / 8) :=
  SelectorRectangle.split_first branch30 branch31

private theorem branch33 : GenieBox (1 / 8) (5 / 32) (3 / 8) (7 / 16) :=
  SelectorRectangle.split_second leaf36 leaf37

private theorem branch34 : GenieBox (1 / 8) (3 / 16) (3 / 8) (7 / 16) :=
  SelectorRectangle.split_first branch33 leaf38

private theorem branch35 : GenieBox (1 / 8) (3 / 16) (3 / 8) (1 / 2) :=
  SelectorRectangle.split_second branch34 leaf39

private theorem branch36 : GenieBox (3 / 16) (1 / 4) (3 / 8) (1 / 2) :=
  SelectorRectangle.split_second leaf40 leaf41

private theorem branch37 : GenieBox (1 / 8) (1 / 4) (3 / 8) (1 / 2) :=
  SelectorRectangle.split_first branch35 branch36

private theorem branch38 : GenieBox (1 / 8) (1 / 4) (1 / 4) (1 / 2) :=
  SelectorRectangle.split_second branch32 branch37

private theorem branch39 : GenieBox 0 (1 / 4) (1 / 4) (1 / 2) :=
  SelectorRectangle.split_first branch27 branch38

private theorem branch40 : GenieBox 0 (1 / 4) 0 (1 / 2) :=
  SelectorRectangle.split_second branch2 branch39

private theorem branch41 : GenieBox (1 / 4) (3 / 8) (1 / 4) (1 / 2) :=
  SelectorRectangle.split_second leaf43 leaf44

private theorem branch42 : GenieBox (3 / 8) (1 / 2) (1 / 4) (1 / 2) :=
  SelectorRectangle.split_second leaf45 leaf46

private theorem branch43 : GenieBox (1 / 4) (1 / 2) (1 / 4) (1 / 2) :=
  SelectorRectangle.split_first branch41 branch42

private theorem branch44 : GenieBox (1 / 4) (1 / 2) 0 (1 / 2) :=
  SelectorRectangle.split_second leaf42 branch43

private theorem branch45 : GenieBox 0 (1 / 2) 0 (1 / 2) :=
  SelectorRectangle.split_first branch40 branch44

private theorem branch46 : GenieBox (1 / 8) (1 / 4) (1 / 2) (3 / 4) :=
  SelectorRectangle.split_second leaf48 leaf49

private theorem branch47 : GenieBox 0 (1 / 4) (1 / 2) (3 / 4) :=
  SelectorRectangle.split_first leaf47 branch46

private theorem branch48 : GenieBox 0 (1 / 4) (1 / 2) 1 :=
  SelectorRectangle.split_second branch47 leaf50

private theorem branch49 : GenieBox (1 / 4) (3 / 8) (1 / 2) (3 / 4) :=
  SelectorRectangle.split_second leaf51 leaf52

private theorem branch50 : GenieBox (3 / 8) (1 / 2) (1 / 2) (3 / 4) :=
  SelectorRectangle.split_second leaf53 leaf54

private theorem branch51 : GenieBox (1 / 4) (1 / 2) (1 / 2) (3 / 4) :=
  SelectorRectangle.split_first branch49 branch50

private theorem branch52 : GenieBox (1 / 4) (1 / 2) (1 / 2) 1 :=
  SelectorRectangle.split_second branch51 leaf55

private theorem branch53 : GenieBox 0 (1 / 2) (1 / 2) 1 :=
  SelectorRectangle.split_first branch48 branch52

private theorem branch54 : GenieBox 0 (1 / 2) 0 1 :=
  SelectorRectangle.split_second branch45 branch53

private theorem branch55 : GenieBox (1 / 2) (5 / 8) (1 / 4) (1 / 2) :=
  SelectorRectangle.split_second leaf57 leaf58

private theorem branch56 : GenieBox (5 / 8) (3 / 4) (1 / 4) (1 / 2) :=
  SelectorRectangle.split_second leaf59 leaf60

private theorem branch57 : GenieBox (1 / 2) (3 / 4) (1 / 4) (1 / 2) :=
  SelectorRectangle.split_first branch55 branch56

private theorem branch58 : GenieBox (1 / 2) (3 / 4) 0 (1 / 2) :=
  SelectorRectangle.split_second leaf56 branch57

private theorem branch59 : GenieBox (3 / 4) (7 / 8) (1 / 4) (1 / 2) :=
  SelectorRectangle.split_second leaf62 leaf63

private theorem branch60 : GenieBox (3 / 4) 1 (1 / 4) (1 / 2) :=
  SelectorRectangle.split_first branch59 leaf64

private theorem branch61 : GenieBox (3 / 4) 1 0 (1 / 2) :=
  SelectorRectangle.split_second leaf61 branch60

private theorem branch62 : GenieBox (1 / 2) 1 0 (1 / 2) :=
  SelectorRectangle.split_first branch58 branch61

private theorem branch63 : GenieBox (1 / 2) (5 / 8) (1 / 2) (3 / 4) :=
  SelectorRectangle.split_second leaf65 leaf66

private theorem branch64 : GenieBox (5 / 8) (3 / 4) (1 / 2) (3 / 4) :=
  SelectorRectangle.split_second leaf67 leaf68

private theorem branch65 : GenieBox (1 / 2) (3 / 4) (1 / 2) (3 / 4) :=
  SelectorRectangle.split_first branch63 branch64

private theorem branch66 : GenieBox (1 / 2) (3 / 4) (1 / 2) 1 :=
  SelectorRectangle.split_second branch65 leaf69

private theorem branch67 : GenieBox (3 / 4) (13 / 16) (1 / 2) (5 / 8) :=
  SelectorRectangle.split_second leaf70 leaf71

private theorem branch68 : GenieBox (27 / 32) (7 / 8) (9 / 16) (5 / 8) :=
  SelectorRectangle.split_second leaf74 leaf75

private theorem branch69 : GenieBox (13 / 16) (7 / 8) (9 / 16) (5 / 8) :=
  SelectorRectangle.split_first leaf73 branch68

private theorem branch70 : GenieBox (13 / 16) (7 / 8) (1 / 2) (5 / 8) :=
  SelectorRectangle.split_second leaf72 branch69

private theorem branch71 : GenieBox (3 / 4) (7 / 8) (1 / 2) (5 / 8) :=
  SelectorRectangle.split_first branch67 branch70

private theorem branch72 : GenieBox (3 / 4) (13 / 16) (5 / 8) (3 / 4) :=
  SelectorRectangle.split_second leaf76 leaf77

private theorem branch73 : GenieBox (27 / 32) (7 / 8) (5 / 8) (11 / 16) :=
  SelectorRectangle.split_second leaf79 leaf80

private theorem branch74 : GenieBox (13 / 16) (7 / 8) (5 / 8) (11 / 16) :=
  SelectorRectangle.split_first leaf78 branch73

private theorem branch75 : GenieBox (13 / 16) (7 / 8) (5 / 8) (3 / 4) :=
  SelectorRectangle.split_second branch74 leaf81

private theorem branch76 : GenieBox (3 / 4) (7 / 8) (5 / 8) (3 / 4) :=
  SelectorRectangle.split_first branch72 branch75

private theorem branch77 : GenieBox (3 / 4) (7 / 8) (1 / 2) (3 / 4) :=
  SelectorRectangle.split_second branch71 branch76

private theorem branch78 : GenieBox (7 / 8) (29 / 32) (9 / 16) (5 / 8) :=
  SelectorRectangle.split_second leaf83 leaf84

private theorem branch79 : GenieBox (29 / 32) (15 / 16) (9 / 16) (5 / 8) :=
  SelectorRectangle.split_second leaf85 leaf86

private theorem branch80 : GenieBox (7 / 8) (15 / 16) (9 / 16) (5 / 8) :=
  SelectorRectangle.split_first branch78 branch79

private theorem branch81 : GenieBox (7 / 8) (15 / 16) (1 / 2) (5 / 8) :=
  SelectorRectangle.split_second leaf82 branch80

private theorem branch82 : GenieBox (15 / 16) (31 / 32) (9 / 16) (5 / 8) :=
  SelectorRectangle.split_second leaf88 leaf89

private theorem branch83 : GenieBox (15 / 16) 1 (9 / 16) (5 / 8) :=
  SelectorRectangle.split_first branch82 leaf90

private theorem branch84 : GenieBox (15 / 16) 1 (1 / 2) (5 / 8) :=
  SelectorRectangle.split_second leaf87 branch83

private theorem branch85 : GenieBox (7 / 8) 1 (1 / 2) (5 / 8) :=
  SelectorRectangle.split_first branch81 branch84

private theorem branch86 : GenieBox (7 / 8) (29 / 32) (5 / 8) (11 / 16) :=
  SelectorRectangle.split_second leaf91 leaf92

private theorem branch87 : GenieBox (29 / 32) (15 / 16) (5 / 8) (21 / 32) :=
  SelectorRectangle.split_first leaf93 leaf94

private theorem branch88 : GenieBox (29 / 32) (15 / 16) (21 / 32) (11 / 16) :=
  SelectorRectangle.split_first leaf95 leaf96

private theorem branch89 : GenieBox (29 / 32) (15 / 16) (5 / 8) (11 / 16) :=
  SelectorRectangle.split_second branch87 branch88

private theorem branch90 : GenieBox (7 / 8) (15 / 16) (5 / 8) (11 / 16) :=
  SelectorRectangle.split_first branch86 branch89

private theorem branch91 : GenieBox (7 / 8) (15 / 16) (5 / 8) (3 / 4) :=
  SelectorRectangle.split_second branch90 leaf97

private theorem branch92 : GenieBox (15 / 16) (61 / 64) (5 / 8) (21 / 32) :=
  SelectorRectangle.split_second leaf98 leaf99

private theorem branch93 : GenieBox (61 / 64) (31 / 32) (5 / 8) (21 / 32) :=
  SelectorRectangle.split_second leaf100 leaf101

private theorem branch94 : GenieBox (15 / 16) (31 / 32) (5 / 8) (21 / 32) :=
  SelectorRectangle.split_first branch92 branch93

private theorem branch95 : GenieBox (15 / 16) (61 / 64) (21 / 32) (11 / 16) :=
  SelectorRectangle.split_second leaf102 leaf103

private theorem branch96 : GenieBox (61 / 64) (31 / 32) (21 / 32) (11 / 16) :=
  SelectorRectangle.split_second leaf104 leaf105

private theorem branch97 : GenieBox (15 / 16) (31 / 32) (21 / 32) (11 / 16) :=
  SelectorRectangle.split_first branch95 branch96

private theorem branch98 : GenieBox (15 / 16) (31 / 32) (5 / 8) (11 / 16) :=
  SelectorRectangle.split_second branch94 branch97

private theorem branch99 : GenieBox (15 / 16) 1 (5 / 8) (11 / 16) :=
  SelectorRectangle.split_first branch98 leaf106

private theorem branch100 : GenieBox (15 / 16) 1 (5 / 8) (3 / 4) :=
  SelectorRectangle.split_second branch99 leaf107

private theorem branch101 : GenieBox (7 / 8) 1 (5 / 8) (3 / 4) :=
  SelectorRectangle.split_first branch91 branch100

private theorem branch102 : GenieBox (7 / 8) 1 (1 / 2) (3 / 4) :=
  SelectorRectangle.split_second branch85 branch101

private theorem branch103 : GenieBox (3 / 4) 1 (1 / 2) (3 / 4) :=
  SelectorRectangle.split_first branch77 branch102

private theorem branch104 : GenieBox (3 / 4) (7 / 8) (3 / 4) 1 :=
  SelectorRectangle.split_second leaf108 leaf109

private theorem branch105 : GenieBox (7 / 8) 1 (3 / 4) 1 :=
  SelectorRectangle.split_second leaf110 leaf111

private theorem branch106 : GenieBox (3 / 4) 1 (3 / 4) 1 :=
  SelectorRectangle.split_first branch104 branch105

private theorem branch107 : GenieBox (3 / 4) 1 (1 / 2) 1 :=
  SelectorRectangle.split_second branch103 branch106

private theorem branch108 : GenieBox (1 / 2) 1 (1 / 2) 1 :=
  SelectorRectangle.split_first branch66 branch107

private theorem branch109 : GenieBox (1 / 2) 1 0 1 :=
  SelectorRectangle.split_second branch62 branch108

private theorem branch110 : GenieBox 0 1 0 1 :=
  SelectorRectangle.split_first branch54 branch109

/-- The rational pointwise inequality in the operational genie bound. -/
theorem genie_integrand_lt {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    selectorObjective (22847 / 200000) (1954 / 100000) 0 (75199 / 100000) a b < 316 / 1000 :=
  branch110 a b ha hb ha hb

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  let decl := ``InfoTheory.Solutions.MacWithFeedbackSupport.genie_integrand_lt
  for ax in ← collectAxioms decl do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"{decl} depends on non-standard axiom {ax}"
