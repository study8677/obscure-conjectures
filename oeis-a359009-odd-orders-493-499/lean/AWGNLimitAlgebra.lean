import RationalCompletionCompleteness
import OrderedFieldProjection

namespace AwgnCompletion

local notation "R" => RatCompletion

theorem limit_const (a : R) : RealConverges (fun _=>a) a := by
  intro ε he
  exact ⟨0,fun _ _ => ⟨by grind,by grind⟩⟩

theorem limit_add (x y : Nat→R) (a b : R)
    (hx : RealConverges x a) (hy : RealConverges y b) :
    RealConverges (fun n=>x n+y n) (a+b) := by
  intro ε he
  have hh : 0 < ε/2 := by grind
  obtain ⟨N,H⟩ := hx (ε/2) hh
  obtain ⟨M,J⟩ := hy (ε/2) hh
  refine ⟨max N M,?_⟩
  intro n hn
  have hi := H n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hj := J n (Nat.le_trans (Nat.le_max_right _ _) hn)
  grind

theorem limit_neg (x : Nat→R) (a : R) (h : RealConverges x a) :
    RealConverges (fun n=> -x n) (-a) := by
  intro ε he
  obtain ⟨N,H⟩ := h ε he
  exact ⟨N,fun n hn=>by have hh := H n hn;grind⟩

theorem limit_preserves_le (x y : Nat→R) (a b : R)
    (hx : RealConverges x a) (hy : RealConverges y b)
    (h : ∃ N, ∀ n, N≤n → x n≤y n) : a≤b := by
  by_cases hab : a≤b
  · exact hab
  have hd : 0 < (a-b)/3 := by grind
  obtain ⟨A,HA⟩ := hx _ hd
  obtain ⟨B,HB⟩ := hy _ hd
  obtain ⟨N,HN⟩ := h
  let m := max (max A B) N
  have hm0 : max A B ≤ m := Nat.le_max_left _ _
  have hmA := Nat.le_trans (Nat.le_max_left A B) hm0
  have hmB := Nat.le_trans (Nat.le_max_right A B) hm0
  have hmN : N ≤ m := Nat.le_max_right _ _
  have hx := HA m hmA
  have hy := HB m hmB
  have hh := HN m hmN
  grind

theorem limit_le_of_eventual_epsilon (x : Nat→R) (a : R)
    (hx : RealConverges x a) (h : ∀ ε:R, 0<ε → ∃ N, ∀ n, N≤n → x n≤ε) :
    a≤0 := by
  by_cases ha : a≤0
  · exact ha
  have he : 0<a/2 := by grind
  have H := limit_preserves_le x (fun _=>a/2) a (a/2) hx (limit_const (a/2)) (h _ he)
  grind

theorem real_mul_cap (a b A B : R) (ha : -A≤a ∧ a≤A)
    (hb : -B≤b ∧ b≤B) :
    - (A*B) ≤ a*b ∧ a*b ≤ A*B := by
  have hA : 0≤A := by grind
  have hB : 0≤B := by grind
  by_cases ap : 0≤a
  · by_cases bp : 0≤b
    · have h1 := AwgnFieldToolkit.mul_le_mul_of_nonneg_right ha.2 bp
      have h2 := AwgnFieldToolkit.mul_le_mul_of_nonneg_left hb.2 hA
      have h3 := AwgnFieldToolkit.mul_nonneg ap bp
      have h4 := AwgnFieldToolkit.mul_nonneg hA hB
      grind
    · have bp' : 0≤-b := by grind
      have hb' : -b≤B := by grind
      have h1 := AwgnFieldToolkit.mul_le_mul_of_nonneg_right ha.2 bp'
      have h2 := AwgnFieldToolkit.mul_le_mul_of_nonneg_left hb' hA
      have h3 := AwgnFieldToolkit.mul_nonneg ap bp'
      have h4 := AwgnFieldToolkit.mul_nonneg hA hB
      grind
  · have ap' : 0≤-a := by grind
    have ha' : -a≤A := by grind
    by_cases bp : 0≤b
    · have h1 := AwgnFieldToolkit.mul_le_mul_of_nonneg_right ha' bp
      have h2 := AwgnFieldToolkit.mul_le_mul_of_nonneg_left hb.2 hA
      have h3 := AwgnFieldToolkit.mul_nonneg ap' bp
      have h4 := AwgnFieldToolkit.mul_nonneg hA hB
      grind
    · have bp' : 0≤-b := by grind
      have hb' : -b≤B := by grind
      have h1 := AwgnFieldToolkit.mul_le_mul_of_nonneg_right ha' bp'
      have h2 := AwgnFieldToolkit.mul_le_mul_of_nonneg_left hb' hA
      have h3 := AwgnFieldToolkit.mul_nonneg ap' bp'
      have h4 := AwgnFieldToolkit.mul_nonneg hA hB
      grind

theorem limit_unique (x : Nat→R) (a b : R) (ha : RealConverges x a) (hb : RealConverges x b) :
    a=b := by
  have h : ∃ N, ∀ n, N≤n → x n≤x n := ⟨0, fun _ _=>AwgnFieldToolkit.le_refl⟩
  exact AwgnFieldToolkit.le_antisymm (limit_preserves_le x x a b ha hb h)
    (limit_preserves_le x x b a hb ha h)

theorem limit_sub (x y : Nat→R) (a b : R)
    (hx : RealConverges x a) (hy : RealConverges y b) :
    RealConverges (fun n=>x n-y n) (a-b) :=
  limit_add x (fun n=> -y n) a (-b) hx (limit_neg y b hy)

theorem eventual_bound (x : Nat→R) (a : R) (hx : RealConverges x a) :
    ∃ B:R, 0<B ∧ ∃ N, ∀ n, N≤n → -B≤x n ∧ x n≤B := by
  obtain ⟨N,H⟩ := hx 1 (by grind)
  classical
  let B : R := (if 0≤a then a else -a)+1
  have hB : 0<B := by unfold B; split <;> grind
  refine ⟨B,hB,N,?_⟩
  intro n hn
  have Hn := H n hn
  unfold B
  split <;> grind

theorem limit_mul (x y : Nat→R) (a b : R)
    (hx : RealConverges x a) (hy : RealConverges y b) :
    RealConverges (fun n=>x n*y n) (a*b) := by
  obtain ⟨B,hB,N,H⟩ := eventual_bound x a hx
  obtain ⟨D,hD,Q,HQ⟩ := eventual_bound (fun _=>b) b (limit_const b)
  have bd := HQ Q (Nat.le_refl Q)
  intro ε hε
  let δ := ε/(2*(B+D))
  have hden : 0 < 2*(B+D) := by grind
  have hdenne : 2*(B+D) ≠ 0 := by grind
  have E : δ*(2*(B+D))=ε := AwgnFieldToolkit.div_mul_cancel hdenne
  have hd : 0 < δ := by
    by_cases Hδ : 0<δ
    · exact Hδ
    have Hδ' : δ≤0 := by grind
    have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_right Hδ' (AwgnFieldToolkit.le_of_lt hden)
    rw [E,AwgnFieldToolkit.zero_mul] at H
    grind
  obtain ⟨P,X⟩ := hx δ hd
  obtain ⟨Q,Y⟩ := hy δ hd
  let S := max N (max P Q)
  refine ⟨S,?_⟩
  intro n hn
  have h0 := H n (Nat.le_trans (Nat.le_max_left N (max P Q)) hn)
  have hPQ := Nat.le_trans (Nat.le_max_right N (max P Q)) hn
  have h1 := X n (Nat.le_trans (Nat.le_max_left P Q) hPQ)
  have h2 := Y n (Nat.le_trans (Nat.le_max_right P Q) hPQ)
  have U : -δ≤x n-a ∧ x n-a≤δ := by grind
  have V : -δ≤y n-b ∧ y n-b≤δ := by grind
  have C1 := real_mul_cap (x n) (y n-b) B δ h0 V
  have C2 := real_mul_cap (x n-a) b δ D U bd
  have E' : 2*(B*δ+δ*D)=ε := by
    calc
      _ = δ*(2*(B+D)) := by grind
      _ = _ := E
  have hsmall : B*δ+δ*D<ε := by grind
  grind

open AwgnFieldProjection (finSum finSum_zero_size finSum_succ dot)

theorem limit_finSum {d : Nat} (x : Nat→Fin d→R) (a : Fin d→R)
    (hx : ∀ i, RealConverges (fun n=>x n i) (a i)) :
    RealConverges (fun n=>finSum (x n)) (finSum a) := by
  induction d with
  | zero =>
    simpa only [finSum_zero_size] using limit_const (0:R)
  | succ d ih =>
    simp only [finSum_succ]
    exact limit_add _ _ _ _ (hx 0) (ih (fun n i=>x n i.succ) (fun i=>a i.succ)
      (fun i=>hx i.succ))

theorem limit_dot {d : Nat} (x y : Nat→Fin d→R) (a b : Fin d→R)
    (hx : ∀ i, RealConverges (fun n=>x n i) (a i))
    (hy : ∀ i, RealConverges (fun n=>y n i) (b i)) :
    RealConverges (fun n=>dot (x n) (y n)) (dot a b) := by
  exact limit_finSum _ _ (fun i=>limit_mul _ _ _ _ (hx i) (hy i))

end AwgnCompletion

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
