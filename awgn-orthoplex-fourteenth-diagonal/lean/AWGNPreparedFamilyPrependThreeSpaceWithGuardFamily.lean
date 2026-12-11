import AWGNPreparedFamilyThreeSpaceWithGuardFamily
import AWGNAppendGuardFamilySizedWitness

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 13000000 in
theorem prepared_family_prepend_three_space_with_guard_family {m n f q a r₀ : Nat}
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
    (D : Fin r₀→CentroidBlock m) (dg : ∀ a,good (D a)) (di : Function.Injective D)
    (da : ∀ d a,D d≠A a) (db : ∀ d i a,D d≠B i a) (df : ∀ d i,D d≠F i)
    (cap : ∀ t i j,i≠j→dot (Z (τ t) (Fin.addCases D F i)) (Z (τ t) (Fin.addCases D F j))≤K)
    (c : Fin (n+7)→R) (x : R) (cn : x=0→∃ j,c j≠0)
    (C : Fin q→Fin (n+7)→R) (g : Fin q→R) (Cn : ∀ i,g i=0→∃ j,C i j≠0)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z (τ t) (F i) j) (y i j))
    (d : Fin r₀→Fin (n+7)→R) (dn : ∀ a,∃ i,d a i≠0)
    (dw : ∀ a,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z (τ t) (D a)) 0) 0)
    (dl : ∀ a i,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z (τ t) (D a)) 0*Z (τ t) (D a) i) (d a i))
    (N : Fin (n+4)→Fin (n+7)→R) (Ni : CoordinateIndependent N)
    (cN : ∀ j,dot (N j) c=0) (CN : ∀ i j,dot (N j) (C i)=0)
    (yN : ∀ i j,dot (N j) (y i)=0) (dN : ∀ a j,dot (N j) (d a)=0) :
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
    let p := (Fin.cases c C : Fin (q+1)→Fin (n+7)→R)
    let e := (Fin.cases x g : Fin (q+1)→R)
    let V : Fin ((q+1)+(r₀+f))→Fin (n+7)→R := Fin.addCases p (Fin.addCases d y)
    let wgt : Fin ((q+1)+(r₀+f))→R := Fin.addCases e (Fin.addCases (fun _ : Fin r₀=>(0:R)) (fun _ : Fin f=>1))
    Nonempty (DependentSizedSubtargetWitness ((q+1)+r₀) good Z F ((q+1)+(r₀+f)-3)) ∨
    ∃ (a : Nat) (I : Fin (a+1)→Fin ((q+1)+(r₀+f))) (c : Fin (a+1)→R),
      1≤a ∧ a≤3 ∧ Function.Injective I ∧ (∀ i,wgt (I i)=0) ∧ (∀ i,0<c i) ∧
      coordinates (fun i=>V (I i)) c=(fun _=>0) ∧
      (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) ∧
      (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) ∧
      (a=3→∀ j,(∀ i,I i≠j)→0<wgt j ∧ V j=(fun _=>0)) := by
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
  let p : Fin (q+1)→Fin (n+7)→R := Fin.cases c C
  let e : Fin (q+1)→R := Fin.cases x g
  have Fg i j : ∀ u,F i≠G j u := Fin.cases (motive:=fun j=>∀ u,F i≠G j u) (fa i) (fb i) j
  have pn i : e i=0→∃ j,p i j≠0 := Fin.cases (motive:=fun i=>e i=0→∃ j,p i j≠0) cn Cn i
  have dN₀ i j : dot (N j) (p i)=0 :=
    Fin.cases (motive:=fun i=>dot (N j) (p i)=0) (cN j) (fun i=>CN i j) i
  let U' := fun t i=>coordinates (fun j=>Z (τ t) (G i j)) (γ t i)
  let L' := fun t i=>orthogonalResidual (fun j=>W (τ t) ((H i).p j)) ((H i).hp t) (U' t i)
  let w' := fun t i=>compactSiteWeight (fun _ : Fin 1=>L' t i) 0
  have we i : RealConverges (fun t=>w' t i) (e i) :=
    Fin.cases (motive:=fun i=>RealConverges (fun t=>w' t i) (e i)) wx zg i
  have wd i j : RealConverges (fun t=>w' t i*L' t i j) (p i j) :=
    Fin.cases (motive:=fun i=>RealConverges (fun t=>w' t i*L' t i j) (p i j)) (wc j) (fun i=>zC i j) i
  let F' : Fin (r₀+f)→CentroidBlock m := Fin.addCases D F
  have Fg' j : good (F' j) :=
    Fin.addCases (motive:=fun j=>good (F' j))
      (fun a=>by simpa only [F',Fin.addCases_left] using dg a)
      (fun a=>by simpa only [F',Fin.addCases_right] using fg a) j
  have Dg d j : ∀ u,D d≠G j u :=
    Fin.cases (motive:=fun j=>∀ u,D d≠G j u) (da d) (db d) j
  have FA' i j : ∀ u,F' i≠G j u :=
    Fin.addCases (motive:=fun i=>∀ u,F' i≠G j u) (fun d=>by simpa only [F',Fin.addCases_left] using Dg d j)
      (fun i=>by simpa only [F',Fin.addCases_right] using Fg i j) i
  rcases prepared_family_three_space_with_guard_family r W Z o good s K S τ ts sp G Gg Gs γ gp gm H D F Fg' FA'
    cap p e pn y yl d dn dw dl N Ni dN₀ yN dN we wd with edges|extra
  · apply Or.inl
    have vals t j : Z (τ t) (F' j) = Fin.addCases (fun d=>Z (τ t) (D d)) (fun i=>Z (τ t) (F i)) j :=
      Fin.addCases (motive:=fun j=>Z (τ t) (F' j) = Fin.addCases
        (fun d=>Z (τ t) (D d)) (fun i=>Z (τ t) (F i)) j)
        (fun _=>by simp only [F',Fin.addCases_left]) (fun _=>by simp only [F',Fin.addCases_right]) j
    have fv t : (fun j=>Z (τ t) (Fin.addCases D F j))=(fun j=>Fin.addCases (fun d=>Z (τ t) (D d)) (fun i=>Z (τ t) (F i)) j) :=
      funext (vals t)
    exact append_guard_family_sized_witness r good Z F G D Gg dg Dg di Gs
      (fun i u j=>Ne.symm (Fg j i u)) df τ ts γ gp gm (by simpa only [fv] using edges)
  · exact Or.inr extra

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
