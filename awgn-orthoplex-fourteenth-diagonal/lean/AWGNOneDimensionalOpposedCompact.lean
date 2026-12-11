import AWGNNonacutePositiveDependenceSupport
import AWGNActiveSupportHasTwo
import AWGNFixedNormalCompressionGeneral

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)

set_option maxHeartbeats 10000000 in
theorem one_dimensional_normal_nonacute_opposed {n d : Nat} (sz : n+1=d)
    (W : Fin n→Fin d→R) (WI : CoordinateIndependent W) (x y : Fin d→R)
    (wx : ∀ i,dot (W i) x=0) (wy : ∀ i,dot (W i) y=0)
    (xn : ∃ j,x j≠0) (yn : ∃ j,y j≠0) (xy : dot x y≤0) :
    (∃ r : R,0<r ∧ ∀ j,x j+r*y j=0) ∧
    ∀ z : Fin d→R,(∀ i,dot (W i) z=0)→dot x z≤0→dot y z≤0→z=(fun _=>0) := by
  subst d
  obtain ⟨T,Te,Ti⟩ := fixed_normal_subspace_dot_compression (d:=1) W WI
  let A : Fin 2→Fin (n+1)→R := Fin.cases x (fun _=>y)
  have an i j : dot (W j) (A i)=0 := Fin.cases (motive:=fun i=>dot (W j) (A i)=0) (wx j) (fun _=>wy j) i
  have dep : ¬CoordinateIndependent A := by
    intro ai
    have C := AwgnFieldProjection.ambient_dimension_bound _ (Ti A an ai)
    omega
  have off i j (ne : i≠j) : dot (A i) (A j)≤0 := by
    revert ne
    refine Fin.cases (motive:=fun i=>i≠j→dot (A i) (A j)≤0) ?_ ?_ i
    · exact Fin.cases (motive:=fun j=>(0:Fin 2)≠j→dot (A 0) (A j)≤0)
        (fun h=>False.elim (h rfl)) (fun _ _=>xy) j
    · intro i
      refine Fin.cases (motive:=fun j=>i.succ≠j→dot (A i.succ) (A j)≤0) ?_ ?_ j
      · intro _;change dot y x≤0; rwa [dot_comm]
      · intro j h;exact False.elim (h (congrArg Fin.succ (Subsingleton.elim _ _)))
  obtain ⟨c,c0,cp,cz,ort,pol⟩ := dependent_nonacute_has_positive_support A off dep
  have cn i : 0<c i := by
    have A0 : ∀ i,∃ l,A i l≠0 := Fin.cases (motive:=fun i=>∃ l,A i l≠0) xn (fun _=>yn)
    obtain ⟨b,k,ct,lo,take,_,ti,_,tp,_,_,_,_⟩ :=
      partition_nonzero_dependence_into_at_least_two A A0 c c0 cp cz ort
    have hb : b=2 := by omega
    subst b
    have cover : i=take 0 ∨ i=take 1 := by
      have h : ∀ x : Fin 2,x=take 0 ∨ x=take 1 := by
        let u := take 0
        let v := take 1
        have uv : u≠v := fun e=> (by decide : (0:Fin 2)≠1) (ti e)
        intro x
        by_cases xu : x=u
        · exact Or.inl xu
        · have U := u.isLt
          have V := v.isLt
          have X := x.isLt
          have n : u.val≠v.val := fun h=>uv (Fin.ext h)
          have n' : x.val≠u.val := fun h=>xu (Fin.ext h)
          exact Or.inr (Fin.ext (by omega))
      exact h i
    rcases cover with h|h
    · rw [h];exact tp 0
    · rw [h];exact tp 1
  refine ⟨positive_two_support_opposed_ratio A c cn cz,?_⟩
  intro z wz zx zy
  have xz := pol z (Fin.cases (motive:=fun i=>dot (A i) z≤0) zx (fun _=>zy)) 0 (cn 0)
  change dot x z=0 at xz
  have Tp (a b : Fin 1→R) : dot a b=a 0*b 0 := by
    unfold dot
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  have tx : T x 0≠0 := by
    intro H
    have C := Te x x wx
    rw [Tp,H,AwgnFieldToolkit.zero_mul] at C
    obtain ⟨i,ni⟩ := xn
    exact ni (AwgnFieldProjection.dot_self_eq_zero _ C.symm i)
  have K := Te x z wx
  rw [Tp,xz] at K
  have tz : T z 0=0 := by grind only
  have D := Te z z wz
  rw [Tp,tz,AwgnFieldToolkit.zero_mul] at D
  exact funext (AwgnFieldProjection.dot_self_eq_zero _ D.symm)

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
