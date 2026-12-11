import AWGNUpperPairBounds

namespace AwgnCompletion
open AwgnFieldProjection (finSum finSum_partition finSum_sub finSum_scale finSum_le
  finSum_add finSum_zero dot dot_comm)
local notation "R" => RatCompletion

def upperLeadingFlag {k g : Nat} (i j : Fin ((k+k)+g)) : Bool :=
  Fin.addCases
    (fun a=>Fin.addCases (fun b=>decide (binaryAxisLabel a≠binaryAxisLabel b)) (fun _=>false) j)
    (fun _=>false) i

theorem upper_pair_classification {k g : Nat} (g1 : 1≤g) (g3 : g≤3)
    (a : R) (ha : 0<a) (hsmall : a≤1/64)
    (i j : Fin ((k+k)+g)) (ne : i≠j) :
    let x := dot (squareFreeUpperCode k g a i) (squareFreeUpperCode k g a j)
    if upperLeadingFlag i j then 0≤x ∧ x≤4*(g:R)*a*a else x≤ -a/2 := by
  revert ne
  refine Fin.addCases (fun i=>?_) (fun i=>?_) i
  · refine Fin.addCases (fun j=>?_) (fun j=>?_) j
    · intro ne x
      simp only [upperLeadingFlag,Fin.addCases_left]
      have ne' : i≠j := fun e=>ne (congrArg (Fin.castAdd g) e)
      by_cases h : binaryAxisLabel i=binaryAxisLabel j
      · simpa [x,h,squareFreeUpperCode,Fin.addCases_left] using binary_same_axis_upper a i j h ne' g1 g3 ha hsmall
      · simpa [x,h,squareFreeUpperCode,Fin.addCases_left] using binary_different_axes_upper (g:=g) a i j h
    · intro ne x
      simpa [x,upperLeadingFlag,squareFreeUpperCode,Fin.addCases_left,Fin.addCases_right] using
        binary_singleton_upper a i j g1 g3 ha hsmall
  · refine Fin.addCases (fun j=>?_) (fun j=>?_) j
    · intro ne x
      simpa [x,upperLeadingFlag,squareFreeUpperCode,Fin.addCases_left,Fin.addCases_right,
        dot_comm (stereoUnit (singletonAxis (k:=k) i) (singletonShift a i))] using
        binary_singleton_upper a j i g1 g3 ha hsmall
    · intro ne x
      have h : i≠j := fun e=>ne (congrArg (Fin.natAdd (k+k)) e)
      simpa [x,upperLeadingFlag,squareFreeUpperCode,Fin.addCases_right] using
        singleton_pair_upper (k:=k) a i j h g1 g3 ha hsmall

theorem fin_sum_distinct_ones {k : Nat} (i : Fin k) :
    finSum (fun j : Fin k=>if i=j then (0:R) else 1)=(k:R)-1 := by
  have E : (fun j : Fin k=>if i=j then (0:R) else 1)=(fun j=>1-mask i j 1) := by
    funext j
    by_cases h : i=j <;> simp [mask,h] <;> grind
  rw [E,finSum_sub,finSum_const_real,mask_one_bucket]
  grind

theorem lead_count_row_binary {k g : Nat} (i : Fin (k+k)) :
    finSum (fun j : Fin ((k+k)+g)=>if upperLeadingFlag (Fin.castAdd g i) j then (1:R) else 0)
       =2*((k:R)-1) := by
  rw [finSum_partition]
  simp only [upperLeadingFlag,Fin.addCases_left,Fin.addCases_right,
    Bool.false_eq_true,ite_false,finSum_zero,AwgnFieldToolkit.add_zero]
  rw [finSum_partition]
  simp only [binaryAxisLabel,Fin.addCases_left,Fin.addCases_right,id_eq]
  have E : (fun j : Fin k=> if decide (binaryAxisLabel i≠j) then (1:R) else 0) =
      (fun j=>if binaryAxisLabel i=j then (0:R) else 1) := by
    funext j
    by_cases H : binaryAxisLabel i=j <;> simp [H]
  change (finSum (fun j : Fin k=>if decide (binaryAxisLabel i≠j) then (1:R) else 0)) +
    (finSum (fun j : Fin k=>if decide (binaryAxisLabel i≠j) then (1:R) else 0))=_
  rw [E,fin_sum_distinct_ones]
  grind

theorem leading_pair_count (k g : Nat) :
    finSum (fun i : Fin ((k+k)+g)=>finSum (fun j=>if upperLeadingFlag i j then (1:R) else 0)) =
      4*((k:R)*(k:R)-(k:R)) := by
  rw [finSum_partition]
  have H : (fun i : Fin g=>finSum (fun j=>if upperLeadingFlag (Fin.natAdd (k+k) i) j then (1:R) else 0)) =
      fun _=>0 := by
    funext i
    simp only [upperLeadingFlag,Fin.addCases_right,Bool.false_eq_true,ite_false,finSum_zero]
  rw [H,finSum_zero,AwgnFieldToolkit.add_zero]
  simp only [lead_count_row_binary,finSum_const_real,natr_add]
  grind

theorem leading_implies_distinct {k g : Nat} (i j : Fin ((k+k)+g))
    (h : upperLeadingFlag i j=true) : i≠j := by
  intro E
  subst j
  refine Fin.addCases (fun a=>?_) (fun a=>?_) i
  · have N : upperLeadingFlag (Fin.castAdd g a) (Fin.castAdd g a)=false := by simp [upperLeadingFlag]
    have H : ∀ j : Fin ((k+k)+g),upperLeadingFlag j j=true→False := by
      intro j
      refine Fin.addCases (fun b=>?_) (fun b=>?_) j <;> simp [upperLeadingFlag]
    exact H _ h
  · have H : ∀ j : Fin ((k+k)+g),upperLeadingFlag j j=true→False := by
      intro j
      refine Fin.addCases (fun b=>?_) (fun b=>?_) j <;> simp [upperLeadingFlag]
    exact H _ h

theorem upper_energy_count_bound (k g : Nat) (g1 : 1≤g) (g3 : g≤3)
    (a s ε : R) (ha : 0<a) (hs : 0<s) (hsmall : a≤1/64) (hε : 0<ε)
    (hlead : (1+ε)*(s*(4*(g:R)*a*a))≤ε) (hother : 1≤ε*(1+(s*a)/2)) :
    orderedTangentEnergy realExp s (squareFreeUpperCode k g a) ≤
      (1+ε)*(4*((k:R)*(k:R)-(k:R)))+(((k+k)+g:Nat):R)*(((k+k)+g:Nat):R)*ε := by
  let m := (k+k)+g
  let f : Fin m→Fin m→R := fun i j=>if upperLeadingFlag i j then 1 else 0
  have hpoint i j :
      (if i=j then 0 else realExp (s*dot (squareFreeUpperCode k g a i) (squareFreeUpperCode k g a j)))≤
        (1+ε)*f i j+ε := by
    by_cases Ej : i=j
    · subst j
      by_cases A : upperLeadingFlag i i=true
      · exact False.elim (leading_implies_distinct _ _ A rfl)
      · simp [A,f,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.zero_add]
        grind
    · have H := upper_pair_classification g1 g3 a ha hsmall i j Ej
      let x := dot (squareFreeUpperCode k g a i) (squareFreeUpperCode k g a j)
      by_cases Q : upperLeadingFlag i j=true
      · have HH : 0≤x ∧ x≤4*(g:R)*a*a := by simpa only [Q,ite_true,x] using H
        have h0 := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt hs) HH.1
        have L := AwgnFieldToolkit.mul_le_mul_of_nonneg_left HH.2 (AwgnFieldToolkit.le_of_lt hs)
        have M := AwgnFieldToolkit.mul_le_mul_of_nonneg_left L (show 0≤1+ε by grind)
        have U := real_exp_nonnegative_argument_near_one (s*x) ε hε h0 (by grind)
        simp only [Ej,ite_false,f,Q,ite_true]
        change realExp (s*x)≤_
        grind
      · have HH : x≤ -a/2 := by simpa only [Q,Bool.false_eq_true,ite_false,x] using H
        have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_left HH (AwgnFieldToolkit.le_of_lt hs)
        have hpos := AwgnFieldToolkit.mul_pos hs ha
        have N := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (show 1+(s*a)/2≤1-s*x by grind)
          (AwgnFieldToolkit.le_of_lt hε)
        have H := real_exp_vanishes_quantitative (s*x) ε (by grind) (by grind)
        simp only [Ej,ite_false,f,Q,Bool.false_eq_true,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.zero_add]
        exact H
  have H := finSum_le _ _ (fun i=>finSum_le _ _ (hpoint i))
  change orderedTangentEnergy realExp s (squareFreeUpperCode k g a)≤
    finSum (fun (i : Fin m)=>finSum (fun j=> (1+ε)*f i j+ε)) at H
  have E : finSum (fun (i : Fin m)=>finSum (fun j=> (1+ε)*f i j+ε))=
      (1+ε)*finSum (fun i=>finSum (f i))+(m:R)*(m:R)*ε := by
    simp only [finSum_add,finSum_scale,finSum_const_real]
    grind
  rw [E,leading_pair_count k g] at H
  exact H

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
