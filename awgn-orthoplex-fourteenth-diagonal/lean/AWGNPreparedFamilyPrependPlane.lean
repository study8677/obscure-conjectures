import AWGNPreparedFamilyPlaneWitness

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 13000000 in
theorem prepared_family_prepend_plane {m n f q a : Nat}
    (ar : Fin q→Nat) (W : Nat→Fin n→Fin (n+7)→R)
    (Z : Nat→CentroidBlock m→Fin (n+7)→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K S : R) (τ : Nat→Nat) (ts : StrictSteps τ) (sp : ∀ t,0<s (τ t))
    (A : Fin (a+1)→CentroidBlock m) (ag : ∀ j,good (A j))
    (B : (i : Fin q)→Fin (ar i+1)→CentroidBlock m) (bg : ∀ i j,good (B i j))
    (ab : ∀ i j k,A j≠B i k) (bb : ∀ i j,i≠j→∀ u v,B i u≠B j v)
    (α : Nat→Fin (a+1)→R) (β : Nat→(i : Fin q)→Fin (ar i+1)→R)
    (ap : ∀ t j,0≤α t j) (am : ∀ t,finSum (α t)=1)
    (bp : ∀ t i j,0≤β t i j) (bm : ∀ t i,finSum (β t i)=1)
    (P : PreparedBlockCrossBudget (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K S A α)
    (Q : ∀ i,PreparedBlockCrossBudget (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K S
      (B i) (fun t=>β t i))
    (F : Fin f→CentroidBlock m) (fg : ∀ j,good (F j))
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j u,F i≠B j u)
    (cap : ∀ t i j,i≠j→dot (Z (τ t) (F i)) (Z (τ t) (F j))≤K)
    (c : Fin (n+7)→R) (x : R) (cn : x=0→∃ j,c j≠0)
    (C : Fin q→Fin (n+7)→R) (g : Fin q→R) (Cn : ∀ i,g i=0→∃ j,C i j≠0)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z (τ t) (F i) j) (y i j))
    (N : Fin (n+5)→Fin (n+7)→R) (Ni : CoordinateIndependent N)
    (cN : ∀ j,dot (N j) c=0) (CN : ∀ i j,dot (N j) (C i)=0)
    (yN : ∀ i j,dot (N j) (y i)=0) :
    let U := fun t=>coordinates (fun j=>Z (τ t) (A j)) (α t)
    let L := fun t=>orthogonalResidual (fun j=>W (τ t) (P.p j)) (P.hp t) (U t)
    let w := fun t=>compactSiteWeight (fun _ : Fin 1=>L t) 0
    let V := fun t i=>coordinates (fun j=>Z (τ t) (B i j)) (β t i)
    let M := fun t i=>orthogonalResidual (fun j=>W (τ t) ((Q i).p j)) ((Q i).hp t) (V t i)
    let z := fun t i=>compactSiteWeight (fun _ : Fin 1=>M t i) 0
    RealConverges w x →
    (∀ j,RealConverges (fun t=>w t*L t j) (c j)) →
    (∀ i,RealConverges (fun t=>z t i) (g i)) →
    (∀ i j,RealConverges (fun t=>z t i*M t i j) (C i j)) →
    let d := (Fin.cases c C : Fin (q+1)→Fin (n+7)→R)
    let e := (Fin.cases x g : Fin (q+1)→R)
    Nonempty (DependentSizedSubtargetWitness (q+1) good Z F ((q+1)+f-2)) ∨
    ∃ (a : Nat) (I : Fin (a+1)→Fin (q+1)) (c : Fin (a+1)→R),
      1≤a ∧ a≤2 ∧ Function.Injective I ∧ (∀ i,e (I i)=0) ∧ (∀ i,0<c i) ∧
      coordinates (fun i=>d (I i)) c=(fun _=>0) ∧
      (∀ j,CoordinateIndependent (fun i=>d (I (omitFamilyIndex j i)))) ∧
      (∀ j,(∀ i,I i≠j)→∀ i,dot (d (I i)) (d j)=0) ∧
      (∀ j i,dot (d (I i)) (y j)=0) := by
  intro U L w V M z wx wc zg zC
  let r : Fin (q+1)→Nat := Fin.cases a ar
  let G : (i : Fin (q+1))→Fin (r i+1)→CentroidBlock m := Fin.cases A B
  let γ (t : Nat) : (i : Fin (q+1))→Fin (r i+1)→R := Fin.cases (α t) (β t)
  have Gg i : ∀ j,good (G i j) := Fin.cases (motive:=fun i=>∀ j,good (G i j)) ag bg i
  have Gs i j : i≠j→∀ u v,G i u≠G j v := by
    revert j
    refine Fin.cases (motive:=fun i=>∀ j,i≠j→∀ u v,G i u≠G j v) ?_ ?_ i
    · intro j
      exact Fin.cases (motive:=fun j=>0≠j→∀ u v,G 0 u≠G j v)
        (fun ne=>False.elim (ne rfl)) (fun j _ u v=>ab j u v) j
    · intro i j
      exact Fin.cases (motive:=fun j=>i.succ≠j→∀ u v,G i.succ u≠G j v)
        (fun _ u v=>Ne.symm (ab i v u))
        (fun j ne=>bb i j (fun h=>ne (congrArg Fin.succ h))) j
  have gp t i : ∀ j,0≤γ t i j := Fin.cases (motive:=fun i=>∀ j,0≤γ t i j) (ap t) (bp t) i
  have gm t i : finSum (γ t i)=1 := Fin.cases (motive:=fun i=>finSum (γ t i)=1) (am t) (bm t) i
  let H (i : Fin (q+1)) : PreparedBlockCrossBudget (fun t=>W (τ t)) (fun t=>Z (τ t)) o good
      (fun t=>s (τ t)) K S (G i) (fun t=>γ t i) :=
    Fin.cases (motive:=fun i=>PreparedBlockCrossBudget (fun t=>W (τ t)) (fun t=>Z (τ t)) o good
      (fun t=>s (τ t)) K S (G i) (fun t=>γ t i)) P Q i
  let d : Fin (q+1)→Fin (n+7)→R := Fin.cases c C
  let e : Fin (q+1)→R := Fin.cases x g
  have Fg i j : ∀ u,F i≠G j u := Fin.cases (motive:=fun j=>∀ u,F i≠G j u) (fa i) (fb i) j
  have dn i : e i=0→∃ j,d i j≠0 := Fin.cases (motive:=fun i=>e i=0→∃ j,d i j≠0) cn Cn i
  have dN i j : dot (N j) (d i)=0 :=
    Fin.cases (motive:=fun i=>dot (N j) (d i)=0) (cN j) (fun i=>CN i j) i
  let U' := fun t i=>coordinates (fun j=>Z (τ t) (G i j)) (γ t i)
  let L' := fun t i=>orthogonalResidual (fun j=>W (τ t) ((H i).p j)) ((H i).hp t) (U' t i)
  let w' := fun t i=>compactSiteWeight (fun _ : Fin 1=>L' t i) 0
  have we i : RealConverges (fun t=>w' t i) (e i) :=
    Fin.cases (motive:=fun i=>RealConverges (fun t=>w' t i) (e i)) wx zg i
  have wd i j : RealConverges (fun t=>w' t i*L' t i j) (d i j) :=
    Fin.cases (motive:=fun i=>RealConverges (fun t=>w' t i*L' t i j) (d i j)) (wc j) (fun i=>zC i j) i
  exact prepared_family_plane_witness r W Z o good s K S τ ts sp G Gg Gs γ gp gm H F fg Fg
    cap d e dn y yl N Ni dN yN we wd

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
