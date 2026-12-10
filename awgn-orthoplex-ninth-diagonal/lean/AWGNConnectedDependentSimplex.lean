import AWGNGeneralNonacuteCount
import AWGNMovingSpan

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent Walk codeGram
  connected_kernel_unique_of_positive)
open AwgnFieldToolkit (mul_nonneg mul_pos le_trans)

/-- Any connected dependent nonacute family gives a strictly positive
affine dependence and an independent proper tail. Its unit
normalization is only used to obtain that dependence, not for L1 bounds. -/
theorem connected_nonacute_dependent_simplex {m d : Nat}
    (X : Fin (m+1)→Fin d→R)
    (pos : ∀ i,0<dot (X i) (X i))
    (off : ∀ i j,i≠j→dot (X i) (X j)≤0)
    (conn : ∀ i j,Walk (codeGram X) i j)
    (dep : ¬CoordinateIndependent X) :
    ∃ l : Fin (m+1)→R,(∀ i,0<l i) ∧ finSum l=1 ∧ coordinates X l=(fun _=>0) ∧
      (∀ c : Fin (m+1)→R,finSum c=0→coordinates X c=(fun _=>0)→∀ i,c i=0) ∧
      CoordinateIndependent (fun i : Fin m=>X i.succ) := by
  have norm i : ∃ u:R,0<u ∧ u*u=dot (X i) (X i) := by
    obtain ⟨u,u0,eu⟩ := nonnegative_real_is_square (dot (X i) (X i)) (AwgnFieldToolkit.le_of_lt (pos i))
    refine ⟨u,?_,eu⟩
    by_cases E : 0<u
    · exact E
    · have Q : u=0 := by grind only
      rw [Q] at eu
      have J := pos i
      grind only
  let u := fun i=>Classical.choose (norm i)
  have up i : 0<u i := (Classical.choose_spec (norm i)).1
  have ue i : u i*u i=dot (X i) (X i) := (Classical.choose_spec (norm i)).2
  let Y := fun i j=>X i j/u i
  have sc i : (fun j=>u i*Y i j)=X i := by
    funext j
    have J := AwgnFieldToolkit.div_mul_cancel (a:=X i j) (show u i≠0 by have P:=up i;grind only)
    dsimp [Y]
    grind only
  have dots i j : dot (X i) (X j)=(u i*u j)*dot (Y i) (Y j) := by
    rw [←sc i,←sc j,dot_scale_left_real,dot_scale_right_real]
    grind only
  have unit i : dot (Y i) (Y i)=1 := by
    have E := (ue i).trans (dots i i)
    have U := mul_pos (up i) (up i)
    by_cases a : dot (Y i) (Y i)=1
    · exact a
    · by_cases b : 0<dot (Y i) (Y i)-1
      · have N := mul_pos U b
        grind only
      · have N := mul_pos U (show 0<1-dot (Y i) (Y i) by grind only)
        grind only
  have nonac i j (ij : i≠j) : dot (Y i) (Y j)≤0 := by
    have P := off i j ij
    rw [dots] at P
    by_cases h : dot (Y i) (Y j)≤0
    · exact h
    · have X := mul_pos (mul_pos (up i) (up j)) (show 0<dot (Y i) (Y j) by grind only)
      grind only
  have edge i j (E : codeGram X i j<0) : codeGram Y i j<0 := by
    change dot (X i) (X j)<0 at E
    change dot (Y i) (Y j)<0
    rw [dots] at E
    by_cases H : dot (Y i) (Y j)<0
    · exact H
    · have Q := mul_nonneg (AwgnFieldToolkit.le_of_lt (mul_pos (up i) (up j)))
        (show 0≤dot (Y i) (Y j) by grind only)
      grind only
  have path (i j : Fin (m+1)) (W : Walk (codeGram X) i j) : Walk (codeGram Y) i j := by
    induction W with
    | zero => exact Walk.zero
    | step W ne lt ih => exact Walk.step ih ne (edge _ _ lt)
  rcases AwgnFieldProjection.connected_unit_block_has_bounded_dependency Y unit nonac
    (fun i j=>path i j (conn i j)) with ind|⟨c,c0,c1,cz,ctail⟩
  · exfalso
    apply dep
    intro b bz i
    have T : ∀ j,finSum (fun i=>(b i*u i)*Y i j)=0 := by
      intro j
      have E : (fun i=>(b i*u i)*Y i j)=(fun i=>b i*X i j) := by
        funext i
        rw [←congrFun (sc i) j]
        grind only
      rw [E]; exact bz j
    have K := ind _ T i
    by_cases P : b i=0
    · exact P
    · by_cases H : 0<b i
      · have R := mul_pos H (up i)
        grind only
      · have R := mul_pos (show 0< -(b i) by grind only) (up i)
        grind only
  · have unique (w : Fin (m+1)→R) (hw : ∀ j,coordinates Y w j=0) : ∃ e,∀ i,w i=e*c i :=
      connected_kernel_unique_of_positive (codeGram Y) c w nonac (fun i j=>path i j (conn i j))
        (fun i=>(c0 i).1) ((AwgnFieldProjection.codeGram_kernel_iff Y c).mpr cz)
        ((AwgnFieldProjection.codeGram_kernel_iff Y w).mpr hw) 0
    let a := fun i=>c i/u i
    have au i : u i*a i=c i := by
      have H := AwgnFieldToolkit.div_mul_cancel (a:=c i) (show u i≠0 by have U:=up i;grind only)
      dsimp [a]
      grind only
    have ap i : 0<a i := by
      have H := mul_pos (c0 i).1 (inverse_positive_of_positive _ (up i))
      dsimp [a]
      grind
    have ap' : 0<finSum a := positive_weight_mass _ (by omega) ap
    let l := normalizedWeights a
    have lp i : 0<l i := by
      have H := mul_pos (ap i) (inverse_positive_of_positive _ ap')
      dsimp [l,normalizedWeights]
      grind
    have XZ : coordinates X l=fun _=>0 := by
      apply coordinates_normalized_weights_zero X a ap'
      intro k
      unfold coordinates
      have E : (fun i=>a i*X i k)=(fun i=>c i*Y i k) := by
        funext i
        rw [←congrFun (sc i) k,←au i]
        grind only
      rw [E]
      exact cz k
    have indep_tail : CoordinateIndependent (fun i : Fin m=>X i.succ) := by
      intro b bz i
      have T : ∀ j,finSum (fun i=>(b i*u i.succ)*Y i.succ j)=0 := by
        intro j
        have E : (fun i=>(b i*u i.succ)*Y i.succ j)=(fun i=>b i*X i.succ j) := by
          funext i
          rw [←congrFun (sc i.succ) j]
          grind only
        rw [E]; exact bz j
      have K := ctail _ T i
      by_cases P : b i=0
      · exact P
      · by_cases H : 0<b i
        · have R := mul_pos H (up i.succ)
          grind only
        · have R := mul_pos (show 0< -(b i) by grind only) (up i.succ)
          grind only
    refine ⟨l,lp,normalized_weights_mass_one _ ap',XZ,?_,indep_tail⟩
    intro b bmass bzero i
    let w := fun i=>u i*b i
    have w0 : ∀ j,coordinates Y w j=0 := by
      intro j
      have H := congrFun bzero j
      unfold coordinates at H ⊢
      have E : (fun i=>w i*Y i j)=(fun i=>b i*X i j) := by
        funext i
        rw [←congrFun (sc i) j]
        dsimp [w]
        grind only
      rwa [E]
    obtain ⟨e,he⟩ := unique w w0
    have RR j : b j=e*a j := by
      have H := he j
      change u j*b j=e*c j at H
      rw [←au j] at H
      by_cases e' : b j=e*a j
      · exact e'
      · by_cases P : 0<b j-e*a j
        · have K := mul_pos (up j) P
          grind only
        · have K := mul_pos (up j) (show 0<e*a j-b j by grind only)
          grind only
    have Z : finSum b=e*finSum a := by
      have E : b=(fun j=>e*a j) := funext RR
      rw [E,AwgnFieldProjection.finSum_scale]
    rw [bmass] at Z
    have e0 : e=0 := by
      by_cases c : e=0
      · exact c
      · by_cases P : 0<e
        · have X := mul_pos P ap'
          grind only
        · have X := mul_pos (show 0< -e by grind only) ap'
          grind only
    rw [RR,e0,AwgnFieldToolkit.zero_mul]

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
