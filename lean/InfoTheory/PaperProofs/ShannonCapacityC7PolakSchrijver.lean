import InfoTheory.Problems.ShannonCapacityC7
import InfoTheory.Known

/-!
# `α(C₇^{⊠5}) ≥ 367` and `Θ(C₇) ≥ 367^{1/5}` on the frozen objects

The certificate `InfoTheory.Known.Certificates.ShannonCapacityC7` records the Polak–Schrijver
bound `367^{1/5} ≤ Θ(C₇)` (S. C. Polak and A. Schrijver, *New lower bound on the Shannon
capacity of C₇ from circular graphs*, Inf. Process. Lett. 143 (2019) 37–40) as *not
certified*. This file certifies it for the exact objects `indepNumber`, `strongPower`,
`cycleGraph 7` and `shannonCapacity` of the frozen statement.

The 367 words are the Polak–Schrijver set: the 327 conflict-free images of the circular code
`{t(1,7,7²,7³,7⁴) : t ∈ ℤ₃₈₂}` (shifted by `(40,123,40,123,40)` and quantised by
`x ↦ ⌊2x/109⌋`) together with the 40-word extension from the paper's appendix (reconstruction
script: `attempts/shannon-capacity-c7/code/c7_polak_schrijver_lean/gen367.py`).

Method: a Boolean checker on lists of naturals, proved sound once, and evaluated by the kernel
(`decide +kernel`; no `native_decide`).
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacityC7PolakSchrijver

open InfoTheory InfoTheory.Known

/-- Two letters `a, b < 7` are equal or adjacent in `C₇`. -/
def nearN (a b : ℕ) : Bool := (a + 7 - b) % 7 ≤ 1 || (a + 7 - b) % 7 == 6

/-- Two words are non-confusable: some coordinate has cyclic distance at least two. -/
def farL : List ℕ → List ℕ → Bool
  | a :: as, b :: bs => !nearN a b || farL as bs
  | _, _ => false

/-- All pairs in the list are non-confusable. -/
def allFar : List (List ℕ) → Bool
  | [] => true
  | x :: xs => xs.all (farL x) && allFar xs

/-- A well-formed word: five letters, each `< 7`. -/
def okW (l : List ℕ) : Bool := l.length == 5 && l.all (fun a => decide (a < 7))

/-- The word of `C₇^{⊠5}` encoded by a list. -/
def toWord (l : List ℕ) : Fin 5 → ZMod 7 := fun i => ((l.getD i.val 0 : ℕ) : ZMod 7)

theorem coord_sound_fin : ∀ a b : Fin 7, nearN a.val b.val = false →
    ¬ (((a.val : ℕ) : ZMod 7) = ((b.val : ℕ) : ZMod 7) ∨
      (cycleGraph 7).Adj ((a.val : ℕ) : ZMod 7) ((b.val : ℕ) : ZMod 7)) := by
  decide

theorem coord_sound {a b : ℕ} (ha : a < 7) (hb : b < 7) (h : nearN a b = false) :
    ¬ ((a : ZMod 7) = (b : ZMod 7) ∨ (cycleGraph 7).Adj (a : ZMod 7) (b : ZMod 7)) :=
  coord_sound_fin ⟨a, ha⟩ ⟨b, hb⟩ h

theorem farL_sound : ∀ x y : List ℕ, farL x y = true →
    ∃ n, n < x.length ∧ n < y.length ∧ nearN (x.getD n 0) (y.getD n 0) = false
  | [], _, h => by simp [farL] at h
  | _ :: _, [], h => by simp [farL] at h
  | a :: as, b :: bs, h => by
    simp only [farL, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with h | h
    · exact ⟨0, by simp, by simp, by simpa using h⟩
    · obtain ⟨n, h1, h2, h3⟩ := farL_sound as bs h
      exact ⟨n + 1, by simpa using h1, by simpa using h2, by simpa using h3⟩

theorem okW_spec {l : List ℕ} (h : okW l = true) : l.length = 5 ∧ ∀ a ∈ l, a < 7 := by
  simp only [okW, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact h

theorem getD_lt {l : List ℕ} (h : ∀ a ∈ l, a < 7) (n : ℕ) : l.getD n 0 < 7 := by
  rw [List.getD_eq_getElem?_getD]
  cases hn : l[n]? with
  | none => simp
  | some a => simpa using h a (List.mem_of_getElem? hn)

/-- Soundness of `farL`: far words are distinct and non-adjacent in `C₇^{⊠5}`. -/
theorem farL_not_adj {x y : List ℕ} (hx : okW x = true) (hy : okW y = true)
    (h : farL x y = true) :
    toWord x ≠ toWord y ∧ ¬ (strongPower (cycleGraph 7) 5).Adj (toWord x) (toWord y) := by
  obtain ⟨hxl, hx7⟩ := okW_spec hx
  obtain ⟨hyl, hy7⟩ := okW_spec hy
  obtain ⟨n, hn, -, hfar⟩ := farL_sound x y h
  rw [hxl] at hn
  have hc := coord_sound (getD_lt hx7 n) (getD_lt hy7 n) hfar
  have hi : ¬ (toWord x ⟨n, hn⟩ = toWord y ⟨n, hn⟩ ∨
      (cycleGraph 7).Adj (toWord x ⟨n, hn⟩) (toWord y ⟨n, hn⟩)) := hc
  refine ⟨fun he => hi (Or.inl (congrFun he _)), fun hadj => hi (hadj.2 ⟨n, hn⟩)⟩

theorem allFar_pairwise : ∀ L : List (List ℕ), allFar L = true →
    L.Pairwise (fun x y => farL x y = true)
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    simp only [allFar, Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons h.1 (allFar_pairwise xs h.2)

/-- Any list of well-formed, pairwise far words gives an independent set of its length. -/
theorem le_indepNumber_of_allFar (L : List (List ℕ)) (hok : L.all okW = true)
    (hfar : allFar L = true) :
    L.length ≤ indepNumber (strongPower (cycleGraph 7) 5) := by
  classical
  have hok' : ∀ x ∈ L, okW x = true := by simpa only [List.all_eq_true] using hok
  have hP := allFar_pairwise L hfar
  -- symmetric version: distinct-position pairs are far in one direction
  have hP' : (L.map toWord).Pairwise (fun u v =>
      u ≠ v ∧ ¬ (strongPower (cycleGraph 7) 5).Adj u v) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hP
    intro x y hx hy hxy
    exact farL_not_adj (hok' x hx) (hok' y hy) hxy
  have hnd : (L.map toWord).Nodup := hP'.imp fun h => h.1
  refine le_indepNumber_iff.2 ⟨(L.map toWord).toFinset, ?_, ?_⟩
  · intro u hu v hv
    rw [List.mem_toFinset] at hu hv
    have : Std.Symm (fun u v : Fin 5 → ZMod 7 => ¬ (strongPower (cycleGraph 7) 5).Adj u v) :=
      ⟨fun a b h h' => h h'.symm⟩
    exact List.Pairwise.forall_of_forall
      (R := fun u v : Fin 5 → ZMod 7 => ¬ (strongPower (cycleGraph 7) 5).Adj u v)
      (fun x _ => (strongPower (cycleGraph 7) 5).loopless.irrefl x)
      (hP'.imp fun h => h.2) hu hv
  · rw [List.toFinset_card_of_nodup hnd, List.length_map]

/-- The Polak–Schrijver 367-word independent set in `C₇^{⊠5}`, as letter lists. -/
def polakSchrijver367 : List (List ℕ) := [
  [0, 0, 0, 6, 3],
  [0, 0, 1, 5, 5],
  [0, 0, 2, 5, 0],
  [0, 0, 3, 3, 4],
  [0, 0, 3, 4, 2],
  [0, 0, 4, 3, 6],
  [0, 0, 5, 2, 1],
  [0, 0, 6, 0, 1],
  [0, 1, 0, 0, 5],
  [0, 1, 1, 0, 0],
  [0, 1, 2, 6, 2],
  [0, 1, 3, 5, 4],
  [0, 1, 4, 5, 6],
  [0, 1, 5, 4, 1],
  [0, 1, 6, 1, 3],
  [0, 2, 0, 2, 0],
  [0, 2, 1, 1, 2],
  [0, 2, 2, 0, 4],
  [0, 2, 3, 0, 6],
  [0, 2, 4, 6, 1],
  [0, 2, 5, 3, 3],
  [0, 2, 5, 5, 3],
  [0, 2, 6, 2, 5],
  [0, 3, 0, 3, 2],
  [0, 3, 0, 4, 0],
  [0, 3, 1, 2, 4],
  [0, 3, 2, 2, 6],
  [0, 3, 3, 1, 1],
  [0, 3, 4, 0, 3],
  [0, 3, 5, 6, 5],
  [0, 3, 6, 4, 5],
  [0, 4, 0, 2, 6],
  [0, 4, 0, 5, 2],
  [0, 4, 1, 1, 1],
  [0, 4, 2, 0, 3],
  [0, 4, 3, 6, 5],
  [0, 4, 4, 6, 0],
  [0, 4, 5, 5, 2],
  [0, 4, 6, 2, 4],
  [0, 4, 6, 6, 0],
  [0, 5, 0, 3, 1],
  [0, 5, 0, 4, 6],
  [0, 5, 1, 2, 3],
  [0, 5, 2, 2, 5],
  [0, 5, 3, 1, 0],
  [0, 5, 4, 0, 2],
  [0, 5, 5, 6, 4],
  [0, 5, 6, 4, 4],
  [0, 6, 0, 5, 1],
  [0, 6, 1, 4, 3],
  [0, 6, 2, 3, 0],
  [0, 6, 3, 2, 2],
  [0, 6, 4, 1, 4],
  [0, 6, 5, 1, 6],
  [0, 6, 6, 6, 6],
  [1, 0, 0, 2, 1],
  [1, 0, 1, 1, 3],
  [1, 0, 2, 0, 5],
  [1, 0, 3, 0, 0],
  [1, 0, 4, 6, 2],
  [1, 0, 5, 3, 4],
  [1, 0, 5, 5, 4],
  [1, 0, 6, 3, 6],
  [1, 1, 0, 3, 3],
  [1, 1, 0, 4, 1],
  [1, 1, 1, 2, 5],
  [1, 1, 2, 2, 0],
  [1, 1, 3, 1, 2],
  [1, 1, 4, 0, 4],
  [1, 1, 5, 0, 6],
  [1, 1, 6, 5, 6],
  [1, 2, 0, 5, 3],
  [1, 2, 1, 4, 5],
  [1, 2, 2, 3, 2],
  [1, 2, 2, 4, 0],
  [1, 2, 3, 2, 4],
  [1, 2, 4, 2, 6],
  [1, 2, 5, 1, 1],
  [1, 2, 6, 6, 1],
  [1, 3, 0, 6, 5],
  [1, 3, 1, 6, 0],
  [1, 3, 2, 5, 2],
  [1, 3, 3, 4, 4],
  [1, 3, 4, 3, 1],
  [1, 3, 4, 4, 6],
  [1, 3, 6, 0, 3],
  [1, 4, 1, 4, 4],
  [1, 4, 2, 3, 1],
  [1, 4, 2, 4, 6],
  [1, 4, 3, 2, 3],
  [1, 4, 4, 1, 5],
  [1, 4, 5, 1, 0],
  [1, 5, 0, 6, 4],
  [1, 5, 1, 6, 6],
  [1, 5, 2, 5, 1],
  [1, 5, 3, 4, 3],
  [1, 5, 4, 3, 0],
  [1, 5, 4, 3, 5],
  [1, 5, 5, 2, 2],
  [1, 5, 6, 0, 2],
  [1, 6, 0, 1, 6],
  [1, 6, 1, 0, 1],
  [1, 6, 2, 6, 3],
  [1, 6, 3, 5, 5],
  [1, 6, 4, 5, 0],
  [1, 6, 5, 4, 2],
  [1, 6, 6, 1, 4],
  [2, 0, 0, 5, 4],
  [2, 0, 1, 5, 6],
  [2, 0, 2, 3, 3],
  [2, 0, 2, 4, 1],
  [2, 0, 3, 2, 5],
  [2, 0, 4, 2, 0],
  [2, 0, 5, 1, 2],
  [2, 0, 6, 6, 2],
  [2, 1, 0, 0, 6],
  [2, 1, 1, 6, 1],
  [2, 1, 2, 5, 3],
  [2, 1, 3, 4, 5],
  [2, 1, 4, 3, 2],
  [2, 1, 4, 4, 0],
  [2, 1, 6, 0, 4],
  [2, 2, 0, 1, 1],
  [2, 2, 1, 0, 3],
  [2, 2, 2, 6, 5],
  [2, 2, 3, 6, 0],
  [2, 2, 4, 5, 2],
  [2, 2, 5, 2, 4],
  [2, 2, 5, 4, 4],
  [2, 2, 6, 2, 6],
  [2, 3, 0, 2, 3],
  [2, 3, 1, 1, 5],
  [2, 3, 2, 1, 0],
  [2, 3, 3, 0, 2],
  [2, 3, 4, 6, 4],
  [2, 3, 5, 6, 6],
  [2, 3, 6, 3, 1],
  [2, 4, 0, 1, 0],
  [2, 4, 1, 0, 2],
  [2, 4, 2, 6, 4],
  [2, 4, 3, 6, 6],
  [2, 4, 4, 5, 1],
  [2, 4, 5, 4, 3],
  [2, 4, 6, 1, 5],
  [2, 4, 6, 5, 1],
  [2, 5, 0, 2, 2],
  [2, 5, 1, 1, 4],
  [2, 5, 2, 1, 6],
  [2, 5, 3, 0, 1],
  [2, 5, 4, 6, 3],
  [2, 5, 5, 5, 5],
  [2, 5, 6, 3, 0],
  [2, 6, 0, 3, 4],
  [2, 6, 0, 4, 2],
  [2, 6, 1, 3, 6],
  [2, 6, 2, 2, 1],
  [2, 6, 3, 1, 3],
  [2, 6, 4, 0, 5],
  [2, 6, 5, 0, 0],
  [2, 6, 6, 5, 0],
  [3, 0, 0, 1, 2],
  [3, 0, 1, 0, 4],
  [3, 0, 2, 0, 6],
  [3, 0, 3, 6, 1],
  [3, 0, 4, 5, 3],
  [3, 0, 5, 4, 5],
  [3, 0, 6, 2, 0],
  [3, 1, 0, 2, 4],
  [3, 1, 1, 2, 6],
  [3, 1, 2, 1, 1],
  [3, 1, 3, 0, 3],
  [3, 1, 4, 6, 5],
  [3, 1, 5, 6, 0],
  [3, 1, 6, 3, 2],
  [3, 2, 0, 4, 4],
  [3, 2, 0, 4, 6],
  [3, 2, 1, 3, 1],
  [3, 2, 2, 2, 3],
  [3, 2, 3, 1, 5],
  [3, 2, 4, 1, 0],
  [3, 2, 5, 0, 2],
  [3, 2, 6, 5, 2],
  [3, 3, 0, 6, 6],
  [3, 3, 1, 5, 1],
  [3, 3, 2, 3, 5],
  [3, 3, 2, 4, 3],
  [3, 3, 3, 3, 0],
  [3, 3, 4, 2, 2],
  [3, 3, 6, 6, 4],
  [3, 4, 0, 3, 5],
  [3, 4, 0, 4, 3],
  [3, 4, 1, 3, 0],
  [3, 4, 2, 2, 2],
  [3, 4, 3, 1, 4],
  [3, 4, 4, 1, 6],
  [3, 4, 5, 0, 1],
  [3, 5, 0, 5, 5],
  [3, 5, 1, 5, 0],
  [3, 5, 2, 3, 4],
  [3, 5, 2, 4, 2],
  [3, 5, 3, 3, 6],
  [3, 5, 4, 2, 1],
  [3, 5, 5, 1, 3],
  [3, 5, 6, 6, 3],
  [3, 6, 0, 0, 0],
  [3, 6, 1, 6, 2],
  [3, 6, 2, 5, 4],
  [3, 6, 3, 5, 6],
  [3, 6, 4, 3, 3],
  [3, 6, 4, 4, 1],
  [3, 6, 5, 2, 5],
  [3, 6, 6, 0, 5],
  [4, 0, 0, 4, 0],
  [4, 0, 0, 4, 5],
  [4, 0, 1, 3, 2],
  [4, 0, 2, 2, 4],
  [4, 0, 3, 2, 6],
  [4, 0, 4, 1, 1],
  [4, 0, 5, 0, 3],
  [4, 0, 6, 5, 3],
  [4, 1, 0, 6, 0],
  [4, 1, 1, 5, 2],
  [4, 1, 2, 4, 4],
  [4, 1, 2, 4, 6],
  [4, 1, 3, 3, 1],
  [4, 1, 4, 2, 3],
  [4, 1, 5, 1, 5],
  [4, 1, 6, 6, 5],
  [4, 2, 0, 0, 2],
  [4, 2, 1, 6, 4],
  [4, 2, 2, 6, 6],
  [4, 2, 3, 5, 1],
  [4, 2, 4, 3, 5],
  [4, 2, 4, 4, 3],
  [4, 2, 5, 3, 0],
  [4, 2, 6, 1, 0],
  [4, 3, 0, 1, 4],
  [4, 3, 1, 1, 6],
  [4, 3, 2, 0, 1],
  [4, 3, 3, 6, 3],
  [4, 3, 4, 5, 5],
  [4, 3, 5, 1, 4],
  [4, 3, 5, 5, 0],
  [4, 3, 6, 2, 2],
  [4, 4, 0, 0, 1],
  [4, 4, 1, 6, 3],
  [4, 4, 2, 5, 5],
  [4, 4, 3, 5, 0],
  [4, 4, 4, 3, 4],
  [4, 4, 4, 4, 2],
  [4, 4, 5, 3, 6],
  [4, 4, 6, 1, 6],
  [4, 5, 0, 1, 3],
  [4, 5, 1, 0, 5],
  [4, 5, 2, 0, 0],
  [4, 5, 3, 6, 2],
  [4, 5, 4, 5, 4],
  [4, 5, 5, 5, 6],
  [4, 5, 6, 2, 1],
  [4, 5, 6, 4, 1],
  [4, 6, 0, 2, 5],
  [4, 6, 1, 2, 0],
  [4, 6, 2, 1, 2],
  [4, 6, 3, 0, 4],
  [4, 6, 4, 0, 6],
  [4, 6, 5, 6, 1],
  [4, 6, 6, 3, 3],
  [5, 0, 0, 0, 3],
  [5, 0, 1, 6, 5],
  [5, 0, 2, 6, 0],
  [5, 0, 3, 5, 2],
  [5, 0, 4, 4, 4],
  [5, 0, 5, 3, 1],
  [5, 0, 6, 1, 1],
  [5, 1, 0, 1, 5],
  [5, 1, 1, 1, 0],
  [5, 1, 2, 0, 2],
  [5, 1, 3, 6, 4],
  [5, 1, 4, 5, 6],
  [5, 1, 5, 5, 1],
  [5, 1, 6, 2, 3],
  [5, 2, 0, 3, 0],
  [5, 2, 1, 2, 2],
  [5, 2, 2, 1, 4],
  [5, 2, 4, 0, 0],
  [5, 2, 5, 6, 3],
  [5, 2, 6, 3, 5],
  [5, 2, 6, 4, 3],
  [5, 3, 0, 5, 0],
  [5, 3, 1, 3, 4],
  [5, 3, 1, 4, 2],
  [5, 3, 3, 2, 0],
  [5, 3, 4, 1, 2],
  [5, 3, 6, 5, 5],
  [5, 4, 0, 3, 6],
  [5, 4, 1, 2, 1],
  [5, 4, 2, 1, 3],
  [5, 4, 3, 0, 5],
  [5, 4, 4, 0, 0],
  [5, 4, 5, 6, 2],
  [5, 4, 6, 3, 4],
  [5, 5, 0, 5, 6],
  [5, 5, 1, 3, 3],
  [5, 5, 1, 4, 1],
  [5, 5, 2, 2, 5],
  [5, 5, 3, 2, 0],
  [5, 5, 4, 1, 2],
  [5, 5, 5, 0, 4],
  [5, 5, 6, 5, 4],
  [5, 6, 0, 6, 1],
  [5, 6, 1, 5, 3],
  [5, 6, 2, 4, 5],
  [5, 6, 3, 3, 2],
  [5, 6, 3, 4, 0],
  [5, 6, 4, 2, 4],
  [5, 6, 5, 2, 6],
  [5, 6, 6, 0, 6],
  [6, 0, 0, 3, 0],
  [6, 0, 1, 2, 2],
  [6, 0, 2, 1, 4],
  [6, 0, 3, 1, 6],
  [6, 0, 4, 0, 1],
  [6, 0, 5, 6, 3],
  [6, 0, 6, 4, 3],
  [6, 0, 6, 4, 5],
  [6, 1, 0, 5, 0],
  [6, 1, 1, 3, 4],
  [6, 1, 1, 4, 2],
  [6, 1, 2, 3, 6],
  [6, 1, 3, 2, 1],
  [6, 1, 4, 1, 3],
  [6, 1, 5, 0, 5],
  [6, 2, 0, 6, 2],
  [6, 2, 1, 5, 4],
  [6, 2, 2, 5, 6],
  [6, 2, 3, 3, 3],
  [6, 2, 3, 4, 1],
  [6, 2, 4, 2, 5],
  [6, 2, 5, 2, 0],
  [6, 2, 6, 0, 0],
  [6, 3, 0, 0, 4],
  [6, 3, 1, 0, 6],
  [6, 3, 2, 6, 1],
  [6, 3, 3, 5, 3],
  [6, 3, 4, 4, 5],
  [6, 3, 5, 4, 0],
  [6, 3, 6, 1, 2],
  [6, 4, 1, 5, 4],
  [6, 4, 3, 3, 2],
  [6, 4, 3, 4, 0],
  [6, 4, 4, 2, 4],
  [6, 4, 5, 2, 6],
  [6, 4, 5, 3, 2],
  [6, 5, 0, 0, 3],
  [6, 5, 1, 0, 5],
  [6, 5, 2, 6, 0],
  [6, 5, 3, 5, 2],
  [6, 5, 4, 4, 4],
  [6, 5, 5, 4, 6],
  [6, 5, 6, 1, 1],
  [6, 6, 0, 2, 5],
  [6, 6, 1, 1, 0],
  [6, 6, 2, 0, 2],
  [6, 6, 3, 6, 4],
  [6, 6, 4, 6, 6],
  [6, 6, 5, 5, 1],
  [6, 6, 6, 2, 3]
]

theorem polakSchrijver367_length : polakSchrijver367.length = 367 := by decide +kernel

theorem polakSchrijver367_ok : polakSchrijver367.all okW = true := by decide +kernel

theorem polakSchrijver367_allFar : allFar polakSchrijver367 = true := by decide +kernel

/-- **Polak–Schrijver (2019)**: `α(C₇^{⊠5}) ≥ 367`. -/
theorem indepNumber_strongPower_cycle7_five_ge :
    367 ≤ indepNumber (strongPower (cycleGraph 7) 5) := by
  have := le_indepNumber_of_allFar polakSchrijver367 polakSchrijver367_ok
    polakSchrijver367_allFar
  rwa [polakSchrijver367_length] at this

/-- **Polak–Schrijver (2019)**: `367^{1/5} ≤ Θ(C₇)`. -/
theorem rpow_367_le_shannonCapacity_cycle7 :
    (367 : ℝ) ^ ((1 : ℝ) / 5) ≤ shannonCapacity (cycleGraph 7) := by
  have h := indepNumber_strongPower_rpow_le_shannonCapacity (cycleGraph 7) (k := 5)
    (by norm_num)
  have h367 : (367 : ℝ) ≤ indepNumber (strongPower (cycleGraph 7) 5) := by
    exact_mod_cast indepNumber_strongPower_cycle7_five_ge
  refine le_trans ?_ h
  push_cast
  exact Real.rpow_le_rpow (by norm_num) h367 (by norm_num)

/-- Decimal form: `3.2578 < Θ(C₇)` (since `3.2578⁵ < 367`). -/
theorem three_point_two_five_seven_eight_lt_shannonCapacity_cycle7 :
    (32578 / 10000 : ℝ) < shannonCapacity (cycleGraph 7) := by
  refine lt_of_lt_of_le ?_ rpow_367_le_shannonCapacity_cycle7
  have h5 : ((32578 / 10000 : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) = 32578 / 10000 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [← h5]
  exact Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)

run_cmd do
  for result in #[``le_indepNumber_of_allFar, ``indepNumber_strongPower_cycle7_five_ge,
      ``rpow_367_le_shannonCapacity_cycle7,
      ``three_point_two_five_seven_eight_lt_shannonCapacity_cycle7] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ShannonCapacityC7PolakSchrijver
