import AWGNPhysicalASRawProjection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 4400000 in
theorem physical_AS_corrected_projection {m n d a b ra rb : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop) (s : Nat→R)
    (K H Q S G : R) (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin a→CentroidBlock m) (B : Fin b→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ j,good (B j)) (AB : ∀ i j,A i≠B j)
    (p : Fin (ra+rb)→Fin n) (pi : ∀ i j,p i=p j→i=j)
    (oa : Fin ra→Fin a) (ob : Fin rb→Fin b)
    (pa : ∀ i,o (p (Fin.castAdd rb i))=A (oa i)) (pb : ∀ j,o (p (Fin.natAdd ra j))=B (ob j))
    (hi : ∀ t,CoordinateIndependent (fun i=>W t (p i)))
    (ha : ∀ t,CoordinateIndependent (fun i : Fin ra=>W t (p (Fin.castAdd rb i))))
    (hb : ∀ t,CoordinateIndependent (fun j : Fin rb=>W t (p (Fin.natAdd ra j))))
    (α θ : Nat→Fin a→R) (β γ : Nat→Fin b→R) (lam mu LA LB : Nat→R)
    (sp : ∀ t,0<s t) (lp : ∀ t,0<lam t) (mp : ∀ t,0<mu t)
    (αp : ∀ t i,0<α t i) (βp : ∀ t j,0<β t j)
    (α1 : ∀ t,finSum (α t)=1) (β1 : ∀ t,finSum (β t)=1)
    (θ0 : ∀ t i,0≤θ t i) (γ0 : ∀ t j,0≤γ t j)
    (LA0 : ∀ t,0≤LA t) (LB0 : ∀ t,0≤LB t)
    (sum : ∀ t,finSum (θ t)+finSum (γ t)=1)
    (lowA : ∀ t i,lam t*α t i≤2*θ t i) (lowB : ∀ t j,mu t*β t j≤2*γ t j)
    (domA : ∀ t i,θ t i≤2*lam t*α t i) (domB : ∀ t j,γ t j≤2*mu t*β t j) :
    let N := fun t D=>centroidRawProfile (Z t D)
    let X := fun t i=>Z t (A i)
    let Y := fun t j=>Z t (B j)
    let PA := fun t=>finSum (fun i=>α t i*N t (A i))
    let PB := fun t=>finSum (fun j=>β t j*N t (B j))
    let U := fun t=>coordinates (X t) (θ t)
    let V := fun t=>coordinates (Y t) (γ t)
    let Wp := fun t i=>W t (p i)
    let P := fun t=>orthogonalResidual (fun i : Fin ra=>Wp t (Fin.castAdd rb i)) (ha t) (U t)
    let Rb := fun t=>orthogonalResidual (fun j : Fin rb=>Wp t (Fin.natAdd ra j)) (hb t) (V t)
    let Pre := fun t j=>P t j+Rb t j
    let D := fun t=>K-dot (coordinates (X t) (α t)) (coordinates (Y t) (β t))
    (∀ t i,N t (A i)≤LA t*α t i) →
    (∀ t j,N t (B j)≤LB t*β t j) →
    RealConverges (fun t=>s t*s t*LA t*PA t) 0 →
    RealConverges (fun t=>s t*s t*LB t*PB t) 0 →
    (∃ J,∀ t,J≤t→0<D t) →
    (∀ i,RealConverges (fun t=>(mu t/lam t)*(s t*s t*D t/(α t i*α t i))) 0) →
    (∀ j,RealConverges (fun t=>(lam t/mu t)*(s t*s t*D t/(β t j*β t j))) 0) →
    let Xall : Nat→Fin (a+b)→Fin d→R := fun t=>Fin.addCases (X t) (Y t)
    let weights : Nat→Fin (a+b)→R := fun t=>Fin.addCases (θ t) (γ t)
    let ρ : Fin (ra+rb)→Fin (a+b) := Fin.addCases (fun i=>Fin.castAdd b (oa i)) (fun j=>Fin.natAdd a (ob j))
    let c0 : Nat→Fin (ra+rb)→R := fun t=>Fin.addCases
      (projectionCoefficients (fun i : Fin ra=>Wp t (Fin.castAdd rb i)) (ha t) (U t))
      (projectionCoefficients (fun i : Fin rb=>Wp t (Fin.natAdd ra i)) (hb t) (V t))
    let c1 := fun t=>projectionCoefficients (Wp t) (hi t) (Pre t)
    let c := fun t i=>c0 t i+c1 t i
    let P_AS := fun t=>orthogonalResidual (Wp t) (hi t) (Pre t)
    ∃ J : Nat,∃ e : Nat→R,(∀ t,0≤e t) ∧ RealConverges e 0 ∧
      (∀ t i,0≤weights (t+J) i) ∧ (∀ t,finSum (weights (t+J))=1) ∧
      (∀ t,P_AS (t+J)=(fun j=>coordinates (Xall (t+J)) (weights (t+J)) j-coordinates (Wp (t+J)) (c (t+J)) j)) ∧
      ∀ t i,s (t+J)*realAbs (c (t+J) i)≤e t*weights (t+J) (ρ i) := by
  intro N X Y PA PB U V Wp P Rb Pre D NA NB la lb pos restA restB Xall weights ρ c0 c1 c P_AS
  let pA := fun (i : Fin ra)=>p (Fin.castAdd rb i)
  let pB := fun (j : Fin rb)=>p (Fin.natAdd ra j)
  have ia : ∀ i j,pA i=pA j→i=j := fun i j h=>Fin.ext
    (congrArg (fun z : Fin (ra+rb)=>z.val) (pi (Fin.castAdd rb i) (Fin.castAdd rb j) h))
  have ib : ∀ i j,pB i=pB j→i=j := fun i j h=>by
    have J := congrArg Fin.val (pi (Fin.natAdd ra i) (Fin.natAdd ra j) h)
    apply Fin.ext
    change ra+i.val=ra+j.val at J
    omega
  have s0 t := le_of_lt (sp t)
  have l0 t := le_of_lt (lp t)
  have m0 t := le_of_lt (mp t)
  have a0 t i := le_of_lt (αp t i)
  have b0 t i := le_of_lt (βp t i)
  obtain ⟨eA,_,eA0,eAL,_,_,ownA,_,_⟩ := physical_adjusted_own_packet W Z o good s K H Q S G frame A ag pA ia oa pa ha
    α θ lam LA a0 α1 θ0 l0 LA0 domA NA la
  obtain ⟨eB,_,eB0,eBL,_,_,ownB,_,_⟩ := physical_adjusted_own_packet W Z o good s K H Q S G frame B bg pB ib ob pb hb
    β γ mu LB b0 β1 γ0 m0 LB0 domB NB lb
  obtain ⟨k,k0,T⟩ := physical_AS_extra_projection W Z o good s K H Q S G frame A B ag bg AB p pi oa ob pa pb hi ha hb
    α θ β γ lam mu LA LB sp lp mp αp βp α1 β1 θ0 γ0 LA0 LB0 domA domB NA NB la lb pos restA restB
  have D0 t : 0≤D t := (T t).1
  obtain ⟨J,ZJ⟩ := (T 0).2
  obtain ⟨fA,fA0,fAL,exA⟩ := extra_merge_projection_rate_envelope s lam mu D α k s0 D0 lp mp αp k0 restA
  obtain ⟨fB,fB0,fBL,exB⟩ := extra_merge_projection_rate_envelope s mu lam D β k s0 D0 mp lp βp k0 restB
  let E := fun t=>2*(eA (t+J)+eB (t+J)+fA (t+J)+fB (t+J))
  have E0 t : 0≤E t := by
    have A:=eA0 (t+J);have B:=eB0 (t+J);have C:=fA0 (t+J);have F:=fB0 (t+J)
    dsimp [E]
    grind only
  have El : RealConverges E 0 := by
    have L := limit_add _ _ _ _ (limit_add _ _ _ _ (limit_add _ _ _ _ eAL eBL) fAL) fBL
    simp only [AwgnFieldToolkit.zero_add] at L
    exact convergence_after_common_tail _ _ (dual_scale_const_limit _ 2 L) J
  have H t := combined_merged_projection_budget (Wp (t+J)) (hi (t+J)) (ha (t+J)) (hb (t+J))
    (X (t+J)) (Y (t+J)) oa ob (θ (t+J)) (α (t+J)) (γ (t+J)) (β (t+J))
    (s (t+J)) (lam (t+J)) (mu (t+J)) (eA (t+J)) (eB (t+J)) (fA (t+J)) (fB (t+J))
    (s0 _) (eA0 _) (eB0 _) (fA0 _) (fB0 _) (θ0 _) (γ0 _) (lowA _) (lowB _) (sum _)
    (ownA _) (ownB _) (fun i=>exA _ (oa i) _ ((ZJ _ (by omega)).1 i))
    (fun j=>exB _ (ob j) _ ((ZJ _ (by omega)).2 j))
  refine ⟨J,E,E0,El,fun t=>(H t).1,fun t=>(H t).2.1,fun t=>(H t).2.2.1,fun t=>(H t).2.2.2⟩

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
