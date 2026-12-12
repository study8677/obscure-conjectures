import AWGNPreparedFamilyPlaneWithGuard
import AWGNAppendGuardFamilySizedWitness

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 13000000 in
theorem prepared_family_prepend_plane_with_guard {m n f q a : Nat}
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
    (D : CentroidBlock m) (dg : good D) (da : ∀ a,D≠A a) (db : ∀ i a,D≠B i a)
    (df : ∀ i,D≠F i)
    (cap : ∀ t i j,i≠j→dot (Z (τ t) (Fin.cases D F i)) (Z (τ t) (Fin.cases D F j))≤K)
    (c : Fin (n+7)→R) (x : R) (cn : x=0→∃ j,c j≠0)
    (C : Fin q→Fin (n+7)→R) (g : Fin q→R) (Cn : ∀ i,g i=0→∃ j,C i j≠0)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z (τ t) (F i) j) (y i j))
    (d : Fin (n+7)→R) (dn : ∃ i,d i≠0)
    (dw : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z (τ t) D) 0) 0)
    (dl : ∀ i,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z (τ t) D) 0*Z (τ t) D i) (d i))
    (N : Fin (n+5)→Fin (n+7)→R) (Ni : CoordinateIndependent N)
    (cN : ∀ j,dot (N j) c=0) (CN : ∀ i j,dot (N j) (C i)=0)
    (yN : ∀ i j,dot (N j) (y i)=0) (dN : ∀ j,dot (N j) d=0) :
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
    let V : Fin ((q+1)+(f+1))→Fin (n+7)→R := Fin.addCases p (Fin.cases d y)
    let wgt : Fin ((q+1)+(f+1))→R := Fin.addCases e (Fin.cases 0 (fun _ : Fin f=>1))
    Nonempty (DependentSizedSubtargetWitness ((q+1)+1) good Z F ((q+1)+f-1)) ∨
    ∃ (a : Nat) (I : Fin (a+1)→Fin ((q+1)+(f+1))) (c : Fin (a+1)→R),
      1≤a ∧ a≤2 ∧ Function.Injective I ∧ (∀ i,wgt (I i)=0) ∧ (∀ i,0<c i) ∧
      coordinates (fun i=>V (I i)) c=(fun _=>0) ∧
      (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) ∧
      (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) ∧
      (a=2→∀ j,(∀ i,I i≠j)→0<wgt j ∧ V j=(fun _=>0)) := by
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
  let F' : Fin (f+1)→CentroidBlock m := Fin.cases D F
  have Fg' j : good (F' j) :=
    Fin.cases (motive:=fun j=>good (F' j)) dg fg j
  have Dg j : ∀ u,D≠G j u :=
    Fin.cases (motive:=fun j=>∀ u,D≠G j u) da db j
  have FA' i j : ∀ u,F' i≠G j u :=
    Fin.cases (motive:=fun i=>∀ u,F' i≠G j u) (Dg j) (fun i=>Fg i j) i
  rcases prepared_family_plane_with_guard r W Z o good s K S τ ts sp G Gg Gs γ gp gm H D F Fg' FA'
    cap p e pn y yl d dn dw dl N Ni dN₀ yN dN we wd with edges|extra
  · apply Or.inl
    have val t (j : Fin (f+1)) : Z (τ t) (Fin.cases D F j)=
        Fin.addCases (fun _ : Fin 1=>Z (τ t) D) (fun a=>Z (τ t) (F a)) (Fin.cast (by omega) j) := by
      refine Fin.cases (motive:=fun j=>Z (τ t) (Fin.cases D F j)=
        Fin.addCases (fun _ : Fin 1=>Z (τ t) D) (fun a=>Z (τ t) (F a)) (Fin.cast (by omega) j)) ?_ ?_ j
      · rw [show Fin.cast (by omega) (0 : Fin (f+1))=Fin.castAdd f (0 : Fin 1) from Fin.ext rfl]
        simp only [Fin.cases_zero,Fin.addCases_left]
      · intro a
        rw [show Fin.cast (by omega) a.succ=Fin.natAdd 1 a from Fin.ext (by simp only [Fin.val_cast,Fin.val_succ,Fin.val_natAdd];omega)]
        simp only [Fin.cases_succ,Fin.addCases_right]
    -- A coordinate-preserving relabeling identifies the singleton-first external family.
    let raw : Nat→Fin ((q+1)+(1+f))→Fin (n+7)→R := fun t=>
      Fin.addCases (U' t) (Fin.addCases (fun _ : Fin 1=>Z (τ t) D) (fun a=>Z (τ t) (F a)))
    let Graw : Nat→Fin ((q+1)+(f+1))→Fin (n+7)→R := fun t=>
      Fin.addCases (U' t) (fun a=>Z (τ t) (Fin.cases D F a))
    have len : (q+1)+(f+1)=(q+1)+(1+f) := by omega
    have eq t j : Graw t j=raw t (Fin.cast len j) := Fin.addCases
      (motive:=fun j=>Graw t j=raw t (Fin.cast len j))
      (fun a=>by
        rw [show Fin.cast len (Fin.castAdd (f+1) a)=Fin.castAdd (1+f) a from Fin.ext rfl]
        simp only [Graw,raw,Fin.addCases_left])
      (fun a=>by
        rw [show Fin.cast len (Fin.natAdd (q+1) a)=Fin.natAdd (q+1) (Fin.cast (by omega) a) from Fin.ext rfl]
        simpa only [Graw,raw,Fin.addCases_right] using val t a) j
    have e' : HasTargetDotEdges ((q+1)+f-1) (fun t j=>raw t (Fin.cast len j)) := by
      have heq : Graw=(fun t j=>raw t (Fin.cast len j)) := funext fun t=>funext (eq t)
      rw [←heq]
      simpa only [show (q+1)+(f+1)-2=(q+1)+f-1 by omega] using edges
    have win := target_dot_edges_injective_lift raw (Fin.cast len)
      (fun _ _ h=>Fin.ext (congrArg (fun i : Fin ((q+1)+(1+f))=>i.val) h)) e'
    exact append_guard_family_sized_witness r good Z F G (fun _ : Fin 1=>D) Gg (fun _=>dg)
      (fun _=>Dg) (fun _ _ _=>Subsingleton.elim _ _) Gs
      (fun i u j=>Ne.symm (Fg j i u)) (fun _=>df) τ ts γ gp gm win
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
