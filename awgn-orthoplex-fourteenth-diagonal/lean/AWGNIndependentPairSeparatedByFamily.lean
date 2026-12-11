import AWGNFourteenthHistoryCoverOneGuardWithFamilyRetainedFullSpan
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot joinVectors CoordinateIndependent)
set_option maxHeartbeats 17000000 in
theorem independent_pair_separated_by_family {n h : Nat}
    (C G : Fin n→R) (H : Fin h→Fin n→R)
    (ind : CoordinateIndependent (Fin.cases C (fun _ : Fin 1=>G)))
    (HI : CoordinateIndependent H)
    (CH : ∀ a,dot C (H a)=0) (GH : ∀ a,dot G (H a)=0) :
    CoordinateIndependent (joinVectors (Fin.cases C H) (fun _ : Fin 1=>G)) := by
  let V : Fin 1→Fin n→R := fun _=>G
  let Y : Fin (h+1)→Fin n→R := Fin.cases C H
  let J := joinVectors Y V
  let R₀ : Fin 2→Fin n→R := Fin.cases C V
  have RV a b : dot (R₀ a) (H b)=0 :=
    Fin.cases (motive:=fun a=>dot (R₀ a) (H b)=0) (CH b) (fun _=>GH b) a
  let Bm := joinVectors R₀ H
  have bi : CoordinateIndependent Bm := AwgnFieldProjection.independent_orthogonal_join _ _ ind HI RV
  let prm : Fin ((h+1)+1)→Fin (2+h) :=
    Fin.addCases (motive:=fun _=>Fin (2+h)) (Fin.cases 0 (fun a=>Fin.natAdd 2 a))
      (fun a=>Fin.castAdd h a.succ)
  have prmI : Function.Injective prm := by
    apply fin_join_injective_disjoint
    · intro a b e
      revert b
      refine Fin.cases (motive:=fun a=>∀ b,Fin.cases (motive:=fun _=>Fin (2+h)) 0
        (fun a=>Fin.natAdd 2 a) a=Fin.cases 0 (fun a=>Fin.natAdd 2 a) b→a=b) ?_ ?_ a
      · intro b
        exact Fin.cases (motive:=fun b=>(0:Fin (2+h))=Fin.cases 0 (fun a=>Fin.natAdd 2 a) b→0=b)
          (fun _=>rfl) (fun b h=>False.elim (by have z:=congrArg Fin.val h;change 0=2+b.val at z;omega)) b
      · intro a b
        exact Fin.cases (motive:=fun b=>Fin.natAdd 2 a=Fin.cases 0 (fun a=>Fin.natAdd 2 a) b→a.succ=b)
          (fun h=>False.elim (by have z:=congrArg Fin.val h;change 2+a.val=0 at z;omega))
          (fun b h=>congrArg Fin.succ (Fin.ext (by have z:=congrArg Fin.val h;change 2+a.val=2+b.val at z;omega))) b
    · intro a b e
      apply Fin.ext
      have h:=congrArg Fin.val e
      change a.val+1=b.val+1 at h
      omega
    · intro a b
      refine Fin.cases (motive:=fun a=>Fin.cases (motive:=fun _=>Fin (2+h)) 0
        (fun a=>Fin.natAdd 2 a) a≠Fin.castAdd h b.succ) ?_ ?_ a
      · intro h
        have z:=congrArg Fin.val h
        change 0=b.val+1 at z
        omega
      · intro a h
        have z:=congrArg Fin.val h
        change 2+a.val=b.val+1 at z
        have bl:=b.isLt
        omega
  have eqJ a : J a=Bm (prm a) :=
    Fin.addCases (motive:=fun a=>J a=Bm (prm a))
      (fun a=>Fin.cases (motive:=fun a=>J (Fin.castAdd 1 a)=Bm (prm (Fin.castAdd 1 a)))
        (by simp only [J,Y,prm,Bm,R₀,joinVectors,Fin.addCases_left,Fin.cases_zero];rfl)
        (fun a=>by simp only [J,Y,prm,Bm,joinVectors,Fin.addCases_left,Fin.cases_succ,Fin.addCases_right]) a)
      (fun a=>by simp only [J,prm,Bm,R₀,V,joinVectors,Fin.addCases_right,Fin.addCases_left,Fin.cases_succ]) a
  have Jind : CoordinateIndependent J := by
    rw [funext eqJ]
    exact independent_injective_owner_subframe Bm bi prm prmI
  exact Jind

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
