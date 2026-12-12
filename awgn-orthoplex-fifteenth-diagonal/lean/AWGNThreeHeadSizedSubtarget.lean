import AWGNAppendGuardFamilySizedWitness

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 12000000 in
theorem three_head_sized_subtarget {m d f a b k : Nat}
    (good : CentroidBlock m→Prop) (Z : Nat→CentroidBlock m→Fin d→R)
    (A : Fin (a+1)→CentroidBlock m) (B : Fin (b+1)→CentroidBlock m) (D : CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (dg : good D)
    (ab : ∀ i j,A i≠B j) (da : ∀ i,D≠A i) (db : ∀ i,D≠B i)
    (F : Fin f→CentroidBlock m) (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (df : ∀ i,D≠F i)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (α : Nat→Fin (a+1)→R) (β : Nat→Fin (b+1)→R)
    (ap : ∀ t i,0≤α t i) (bp : ∀ t i,0≤β t i) (am : ∀ t,finSum (α t)=1) (bm : ∀ t,finSum (β t)=1)
    (ed : HasTargetDotEdges k (fun t=>Fin.addCases (motive:=fun _=>Fin d→R)
      (Fin.cases (coordinates (fun i=>Z (σ t) (A i)) (α t))
        (Fin.cases (coordinates (fun i=>Z (σ t) (B i)) (β t)) (fun _ : Fin 1=>Z (σ t) D)))
      (fun i=>Z (σ t) (F i)))) :
    Nonempty (DependentSizedSubtargetWitness 3 good Z F k) := by
  let ar : Fin 3→Nat := Fin.cases a (Fin.cases b (fun _ : Fin 1=>0))
  let C : (j : Fin 3)→Fin (ar j+1)→CentroidBlock m :=
    Fin.cases (motive:=fun j=>Fin (ar j+1)→CentroidBlock m) A
      (Fin.cases (motive:=fun j=>Fin (ar j.succ+1)→CentroidBlock m) B (fun _ _=>D))
  let γ : Nat→(j : Fin 3)→Fin (ar j+1)→R := fun t=>
    Fin.cases (motive:=fun j=>Fin (ar j+1)→R) (α t)
      (Fin.cases (motive:=fun j=>Fin (ar j.succ+1)→R) (β t) (fun _ _=>1))
  have G j : ∀ i,good (C j i) :=
    Fin.cases (motive:=fun j=>∀ i,good (C j i)) ag
      (Fin.cases (motive:=fun j=>∀ i,good (C j.succ i)) bg (fun _ _=>dg)) j
  have Af j : ∀ i k,C j i≠F k :=
    Fin.cases (motive:=fun j=>∀ i k,C j i≠F k) (fun i k=>Ne.symm (fa k i))
      (Fin.cases (motive:=fun j=>∀ i k,C j.succ i≠F k) (fun i k=>Ne.symm (fb k i)) (fun _ _ k=>df k)) j
  have P t j : ∀ i,0≤γ t j i :=
    Fin.cases (motive:=fun j=>∀ i,0≤γ t j i) (ap t)
      (Fin.cases (motive:=fun j=>∀ i,0≤γ t j.succ i) (bp t) (fun j i=>by change (0:R)≤1;grind only)) j
  have M t j : finSum (γ t j)=1 :=
    Fin.cases (motive:=fun j=>finSum (γ t j)=1) (am t)
      (Fin.cases (motive:=fun j=>finSum (γ t j.succ)=1) (bm t)
        (fun j=>by
          change finSum (fun _ : Fin 1=>(1:R))=1
          simp only [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero])) j
  have sep j l (ne : j≠l) : ∀ u w,C j u≠C l w := by
    revert ne
    refine Fin.cases (motive:=fun j=>j≠l→∀ u w,C j u≠C l w) ?_ ?_ j
    · exact Fin.cases (motive:=fun l=>0≠l→∀ u w,C 0 u≠C l w) (fun e=>(e rfl).elim)
        (Fin.cases (motive:=fun l=>0≠l.succ→∀ u w,C 0 u≠C l.succ w)
          (fun _=>ab) (fun _ _ u _=>Ne.symm (da u))) l
    · intro j
      refine Fin.cases (motive:=fun l=>j.succ≠l→∀ u w,C j.succ u≠C l w) ?_ ?_ l
      · exact Fin.cases (motive:=fun j=>j.succ≠0→∀ u w,C j.succ u≠C 0 w)
          (fun _ u w=>Ne.symm (ab w u)) (fun _ _ _ w=>da w) j
      · intro l
        refine Fin.cases (motive:=fun j=>j.succ≠l.succ→∀ u w,C j.succ u≠C l.succ w) ?_ ?_ j
        · exact Fin.cases (motive:=fun l=>(0:Fin 2).succ≠l.succ→∀ u w,C (0:Fin 2).succ u≠C l.succ w)
            (fun e=>(e rfl).elim) (fun _ _ u _=>Ne.symm (db u)) l
        · intro j
          refine Fin.cases (motive:=fun l=>j.succ.succ≠l.succ→∀ u w,C j.succ.succ u≠C l.succ w) ?_ ?_ l
          · exact fun _ _ w=>db w
          · intro l e
            have h : j=l := Fin.ext (by have p:=j.isLt;have q:=l.isLt;omega)
            exact (e (congrArg (fun x : Fin 1=>x.succ.succ) h)).elim
  refine ⟨⟨σ,ss,ar,C,G,sep,Af,γ,P,M,?_⟩⟩
  have eq t : (fun j=>coordinates (fun u=>Z (σ t) (C j u)) (γ t j))=
      Fin.cases (motive:=fun _=>Fin d→R) (coordinates (fun i=>Z (σ t) (A i)) (α t))
        (Fin.cases (coordinates (fun i=>Z (σ t) (B i)) (β t)) (fun _ : Fin 1=>Z (σ t) D)) := by
    funext j
    let P : Fin 3→Fin d→R := Fin.cases (motive:=fun _=>Fin d→R)
      (coordinates (fun i=>Z (σ t) (A i)) (α t))
      (Fin.cases (coordinates (fun i=>Z (σ t) (B i)) (β t)) (fun _ : Fin 1=>Z (σ t) D))
    change coordinates (fun u=>Z (σ t) (C j u)) (γ t j)=P j
    refine Fin.cases (motive:=fun j=>coordinates (fun u=>Z (σ t) (C j u)) (γ t j)=P j) rfl ?_ j
    refine Fin.cases (motive:=fun j=>coordinates (fun u=>Z (σ t) (C j.succ u)) (γ t j.succ)=P j.succ) rfl ?_
    intro j
    change coordinates (fun _ : Fin 1=>Z (σ t) D) (fun _=>1)=Z (σ t) D
    funext u
    simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
      AwgnFieldToolkit.add_zero,Lean.Grind.Semiring.one_mul]
  simpa only [eq] using ed

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
