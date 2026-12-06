import InfoTheory.PaperProofs.CubicFeiSharpSupport.Pivot

open scoped BigOperators

namespace InfoTheory.PaperProofs.CubicFeiSharp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def massOne (b : Bit) : ℝ := if b = 1 then 1 else 0

private def natOne (b : Bit) : ℕ := if b = 1 then 1 else 0

private lemma pair_count (x y a b r : Bit) :
    massOne ((x+a)*(y+b)+r) + massOne ((x+1+a)*(y+b)+r) +
      massOne ((x+a)*(y+1+b)+r) + massOne ((x+1+a)*(y+1+b)+r) =
        1 + 2 * massOne r := by
  have h : ∀ x y a b r : Bit,
      natOne ((x+a)*(y+b)+r) + natOne ((x+1+a)*(y+b)+r) +
        natOne ((x+a)*(y+1+b)+r) + natOne ((x+1+a)*(y+1+b)+r) =
          1 + 2 * natOne r := by decide
  have he (b : Bit) : (natOne b : ℝ) = massOne b := by
    by_cases hb : b=1 <;> simp [natOne,massOne,hb]
  have hc := congrArg (fun n : ℕ => (n : ℝ)) (h x y a b r)
  push_cast at hc
  simpa only [he] using hc

private lemma avg_over_flips (f : Cube ι → ℝ) (i j : ι) :
    avg f = avg (fun x => (f x+f (flip x i)+f (flip x j)+f (flip (flip x i) j))/4) := by
  simp_rw [div_eq_inv_mul]
  rw [avg_const_mul,avg_add,avg_add,avg_add]
  have hi : avg (fun x => f (flip x i)) = avg f := avg_equiv (Equiv.addRight (bitUnit i)) f
  have hj : avg (fun x => f (flip x j)) = avg f := avg_equiv (Equiv.addRight (bitUnit j)) f
  have hij : avg (fun x => f (flip (flip x i) j)) = avg f :=
    avg_equiv ((Equiv.addRight (bitUnit i)).trans (Equiv.addRight (bitUnit j))) f
  rw [hi,hj,hij]
  ring

private theorem density_of_pivot {Q A B R : Cube ι → Bit} {i j : ι} (hij : i ≠ j)
    (hA : ∀ x, A (reset {i,j} x) = A x) (hB : ∀ x, B (reset {i,j} x) = B x)
    (hR : ∀ x, R (reset {i,j} x) = R x)
    (hQ : ∀ x, Q x = (x i+A x)*(x j+B x)+R x) :
    density Q = 1/4 + density R/2 := by
  change avg (fun x => massOne (Q x)) = _
  rw [avg_over_flips _ i j]
  have hr (x : Cube ι) : (massOne (Q x)+massOne (Q (flip x i))+massOne (Q (flip x j))+
        massOne (Q (flip (flip x i) j)))/4 = 1/4 + (1/2)*massOne (R x) := by
    have hflip (P : Cube ι → Bit) (hP : ∀ x, P (reset {i,j} x) = P x)
        {k : ι} (hk : k ∈ ({i,j} : Finset ι)) (x : Cube ι) : P (flip x k) = P x := by
      rw [← hP (flip x k), reset_after_flip hk, hP x]
    simp_rw [hQ]
    rw [flip_apply_self, flip_apply_of_ne _ hij.symm, flip_apply_self, flip_apply_of_ne _ hij,
      flip_apply_of_ne _ hij, flip_apply_self, flip_apply_self, flip_apply_of_ne _ hij.symm]
    simp only [hflip A hA (Finset.mem_insert_self _ _), hflip A hA (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
      hflip B hB (Finset.mem_insert_self _ _), hflip B hB (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
      hflip R hR (Finset.mem_insert_self _ _), hflip R hR (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
    rw [pair_count]
    ring
  simp_rw [hr,avg_add,avg_const,avg_const_mul]
  change _ + (1/2)*density R = _
  ring

private theorem quadratic_pivot_of_pair {Q : Cube ι → Bit} (hQ : DegreeLE 2 Q)
    {i j : ι} (hij : i ≠ j) (hPair : derivative (derivative Q i) j = fun _ => 1) :
    ∃ A B R : Cube ι → Bit, DegreeLE 1 A ∧ DegreeLE 1 B ∧ DegreeLE 2 R ∧
      (∀ x, A (reset {i,j} x) = A x) ∧ (∀ x, B (reset {i,j} x) = B x) ∧
      (∀ x, R (reset {i,j} x) = R x) ∧
      (∀ x, Q x = (x i+A x)*(x j+B x)+R x) := by
  let A := fun x => derivative Q j (reset {i,j} x)
  let B := fun x => derivative Q i (reset {i,j} x)
  let R := fun x => Q (reset {i,j} x) + A x*B x
  have hA : DegreeLE 1 A := degree_reset (degree_derivative hQ j) _
  have hB : DegreeLE 1 B := degree_reset (degree_derivative hQ i) _
  refine ⟨A,B,R,hA,hB,degree_add (degree_reset hQ _) (degree_mul hA hB), ?_,?_,?_,?_⟩
  · intro x
    simp [A,reset_union]
  · intro x
    simp [B,reset_union]
  · intro x
    simp [R,A,B,reset_union]
  · intro x
    rw [reconstruct_two Q hij x, hPair, mul_one]
    change Q (reset {i,j} x) + x i*B x + x j*A x + x i*x j =
      (x i+A x)*(x j+B x)+(Q (reset {i,j} x)+A x*B x)
    rw [add_mul, mul_add, mul_add]
    have h := bit_add_self (A x*B x)
    linear_combination -h


/-- A specified nonzero quadratic pivot is completed by the two affine shifts
obtained from the corresponding first derivatives. -/
theorem quadratic_quarter_at_pair {Q : Cube ι → Bit} {i j : ι} (hQ : DegreeLE 2 Q)
    (hij : i ≠ j) (hPair : derivative (derivative Q i) j = fun _ => 1)
    (hm : density Q = 1/4) (x : Cube ι) :
    Q x = (x i+derivative Q j (reset {i,j} x))*(x j+derivative Q i (reset {i,j} x)) := by
  let A := fun x => derivative Q j (reset {i,j} x)
  let B := fun x => derivative Q i (reset {i,j} x)
  let R := fun x => Q (reset {i,j} x) + A x*B x
  have hr (P : Cube ι → Bit) (x : Cube ι) :
      P (reset {i,j} (reset {i,j} x)) = P (reset {i,j} x) := by rw [reset_union,Finset.union_self]
  have hEq (x : Cube ι) : Q x = (x i+A x)*(x j+B x)+R x := by
    rw [reconstruct_two Q hij x,hPair,mul_one]
    change Q (reset {i,j} x) + x i*B x + x j*A x + x i*x j =
      (x i+A x)*(x j+B x)+(Q (reset {i,j} x)+A x*B x)
    rw [add_mul,mul_add,mul_add]
    linear_combination -(bit_add_self (A x*B x))
  have hd := density_of_pivot (A := A) (B := B) (R := R) hij
    (fun x => hr (derivative Q j) x) (fun x => hr (derivative Q i) x)
    (fun x => by simp only [R,A,B,hr]) hEq
  have hR := (density_eq_zero_iff R).mp (by rw [hm] at hd; linarith only [hd])
  simpa only [hR,Pi.zero_apply,add_zero] using hEq x

lemma quadratic_density_zero_or_quarter_le {Q : Cube ι → Bit} (hQ : DegreeLE 2 Q) :
    density Q = 0 ∨ 1/4 ≤ density Q := by
  rcases pow_two_coeff_exists hQ with h | ⟨i,j,hij,hPair⟩
  · obtain ⟨c,t,rfl⟩ := degree_one_affine h
    by_cases ht : t=0
    · subst t
      rcases bit_cases c with rfl | rfl <;> simp [affine,density] <;> norm_num
    · right
      rw [density_affine_of_ne_zero c ht]
      norm_num
  · obtain ⟨A,B,R,_,_,_,hA,hB,hR,hQ⟩ := quadratic_pivot_of_pair hQ hij hPair
    right
    rw [density_of_pivot hij hA hB hR hQ]
    linarith only [density_nonneg R]

/-- A quadratic derivative of mass one quarter is the product of two
affine bits. Each bit has its own pivot, and the shifts ignore both pivots. -/
theorem quadratic_quarter_structure {Q : Cube ι → Bit} (hQ : DegreeLE 2 Q)
    (hquarter : density Q = 1/4) :
    ∃ i j : ι, i ≠ j ∧ ∃ c d : Bit, ∃ a b : Cube ι,
      a i = 0 ∧ a j = 0 ∧ b i = 0 ∧ b j = 0 ∧
      ∀ x, Q x = (x i+affine c a x)*(x j+affine d b x) := by
  rcases pow_two_coeff_exists hQ with h | ⟨i,j,hij,hPair⟩
  · obtain ⟨c,t,rfl⟩ := degree_one_affine h
    by_cases ht : t=0
    · subst t
      rcases bit_cases c with rfl | rfl <;> norm_num [affine,density] at hquarter
    · rw [density_affine_of_ne_zero c ht] at hquarter
      norm_num at hquarter
  · obtain ⟨A,B,R,hA,hB,_,hAr,hBr,hRr,hQ⟩ := quadratic_pivot_of_pair hQ hij hPair
    have hz := density_of_pivot hij hAr hBr hRr hQ
    rw [hquarter] at hz
    have hR := (density_eq_zero_iff R).mp (show density R = 0 by linarith only [hz])
    obtain ⟨c,a,rfl⟩ := degree_one_affine hA
    obtain ⟨d,b,rfl⟩ := degree_one_affine hB
    have hOff (k : ι) (hk : k ∈ ({i,j} : Finset ι)) :
        reset {i,j} (bitUnit k) = 0 := by
      funext m
      by_cases hm : m=k
      · subst m
        simp [reset,hk]
      · simp [reset,bitUnit,Pi.single_eq_of_ne hm]
    have ha (k : ι) (hk : k ∈ ({i,j} : Finset ι)) : a k = 0 := by
      have h := hAr (bitUnit k)
      rw [hOff k hk] at h
      simp [affine] at h
      exact h
    have hb (k : ι) (hk : k ∈ ({i,j} : Finset ι)) : b k = 0 := by
      have h := hBr (bitUnit k)
      rw [hOff k hk] at h
      simp [affine] at h
      exact h
    refine ⟨i,j,hij,c,d,a,b,ha i (by simp),ha j (by simp),hb i (by simp),hb j (by simp),?_⟩
    intro x
    simpa [hR] using hQ x

theorem quadratic_influence_gap {Q : Cube ι → Bit} (hQ : DegreeLE 2 Q) :
    density Q = 0 ∨ density Q = 1/4 ∨ 3/8 ≤ density Q := by
  rcases pow_two_coeff_exists hQ with h | ⟨i,j,hij,hPair⟩
  · obtain ⟨c,t,rfl⟩ := degree_one_affine h
    by_cases ht : t=0
    · subst t
      rcases bit_cases c with rfl | rfl <;> norm_num [affine,density]
    · rw [density_affine_of_ne_zero c ht]
      norm_num
  · obtain ⟨A,B,R,_,_,hR,hAr,hBr,hRr,hQ⟩ := quadratic_pivot_of_pair hQ hij hPair
    rw [density_of_pivot hij hAr hBr hRr hQ]
    rcases quadratic_density_zero_or_quarter_le hR with hz | hz
    · right; left; rw [hz]; ring
    · right; right; linarith only [hz]

end InfoTheory.PaperProofs.CubicFeiSharp
