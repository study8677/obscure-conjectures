import AWGNTwelfthLoneGuardActivatedPlaneSized
import AWGNTwelfthCalibratedOpposedLoneGuardComplete
import AWGNTwelfthThreeGroupsTailCount

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent joinVectors finSum)
open AwgnBisection (StrictSteps)

def FirstMixedGuardFamilyPacket.loneGuardPlaneFullTriple {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : LowOneGuardInitialActivationSixResidual B i j d P y} {I : Fin 2→Fin B.q}
    (R0 : FirstMixedGuardFamilyPacket H I) : Prop :=
    let ρ := fun t=>H.stage.σ (R0.σ t)
    let C := fun u=>B.A (I u)
    let pc := fun u=>(P.cov (I u)).pk
    let UA := fun t=>coordinates (fun u=>Z (ρ t) (B.activatesOneSites i d u)) (H.stage.θ (R0.σ t))
    let UB := fun t u=>coordinates (fun a=>Z (ρ t) (C u a)) ((pc u).α (ρ t))
    let Raw : Nat→Fin ((2+f)+1)→Fin (n+6)→R := fun t=>Fin.cases (UA t) (Fin.addCases (UB t) (fun u=>Z (ρ t) (B.F u)))
    let xP := fun t=>orthogonalResidual (fun u=>P.W (ρ t) (R0.head.p u)) (R0.head.hp t) (UA t)
    let RP := fun t k=>orthogonalResidual (fun a=>P.W (ρ t) ((pc k).p a)) ((pc k).h (ρ t)) (UB t k)
    let Proj : Nat→Fin ((2+f)+1)→Fin (n+6)→R := fun t=>Fin.cases (xP t) (Fin.addCases (RP t) (fun u=>Z (ρ t) (B.F u)))
    let g : Fin ((2+f)+1)→R := Fin.cases R0.Ω (Fin.addCases (fun u=>(pc u).weight) (fun _ : Fin f=>1))
    let V : Fin ((2+f)+1)→Fin (n+6)→R := Fin.cases R0.x (Fin.addCases (fun u=>(pc u).val) y)
    ((∀ u v,u≠v→RelativeScoreTail (fun t=>dot (Raw t u) (Raw t v)) (fun t=>dot (Proj t u) (Proj t v)) K) ∧
      ∃ (J : Fin 3→Fin ((2+f)+1)) (c : Fin 3→R),
        Function.Injective J ∧ (∀ i,g (J i)=0) ∧
        (∀ i,0<c i) ∧ coordinates (fun i=>V (J i)) c=(fun _=>0) ∧
        (∀ j,CoordinateIndependent (fun i=>V (J (omitFamilyIndex j i)))) ∧
        (∀ j,(∀ i,J i≠j)→∀ i,dot (V (J i)) (V j)=0) ∧
        (∀ j,(∀ i,J i≠j)→0<g j ∧ V j=(fun _=>0) ∧ ∀ k,RealConverges (fun t=>Proj t j k) 0))

set_option maxHeartbeats 20000000 in
theorem FirstMixedGuardFamilyPacket.lone_guard_after_activation_only_triple_pending {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : LowOneGuardInitialActivationSixResidual B i j d P y} {I : Fin 2→Fin B.q}
    (R0 : FirstMixedGuardFamilyPacket H I) (ii : Function.Injective I)
    (ni : ∀ k,I k≠i)
    (rank : B.k i+(B.k (I 0)+B.k (I 1))=3)
    (iz : (P.cov i).pk.weight=0) (r₀ : R) (rp₀ : 0<r₀)
    (op₀ : ∀ a,(P.cov i).pk.val a+r₀*v (B.D d) a=0) (K0 : 0≤K)
    (guardOr : ∀ u,dot (v (B.D d)) (P.cov (I u)).pk.val=0)
    (guardY : ∀ u,dot (v (B.D d)) (y u)=0)
    (sp : ∀ t,0<s t) (yl : ∀ u a,RealConverges (fun t=>Z t (B.F u) a) (y u a)) :
    Nonempty (ThreeGroupSizedSubtargetWitness (fun D=>D∈base) Z B.F (f+1)) ∨
    (Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSixResidual base Z B.F (f+1)) ∨
    B.opposed_two_macros P ∨ R0.loneGuardPlaneFullTriple := by
  rcases R0.lone_guard_after_activation_plane_sized_routes ii ni rank guardOr guardY sp yl with win|⟨rel,a,J,c,lo,hi,Ji,Jz,cp,cz,bas,others,full⟩
  · exact Or.inl win
  have aa : a=1 ∨ a=2 := by omega
  rcases aa with rfl|rfl
  · let p := fun l=>(P.cov (I l)).pk
    let V : Fin ((2+f)+1)→Fin (n+6)→R := Fin.cases R0.x (Fin.addCases (fun k=>(p k).val) y)
    let Ω : Fin ((2+f)+1)→R := Fin.cases R0.Ω (Fin.addCases (fun k=>(p k).weight) (fun _ : Fin f=>1))
    let u := fun k : Fin 2=>(Fin.castAdd f k).succ
    let vF := fun k : Fin f=>(Fin.natAdd 2 k).succ
    have sort k (w : Ω k=0) : k=0 ∨ ∃ a,k=u a := by
      revert w
      refine Fin.cases (motive:=fun k=>Ω k=0→k=0 ∨ ∃ a,k=u a) (fun _=>Or.inl rfl) ?_ k
      intro k
      refine Fin.addCases (motive:=fun k=>Ω k.succ=0→k.succ=0 ∨ ∃ a,k.succ=u a)
        (fun k _=>Or.inr ⟨k,rfl⟩) ?_ k
      intro k z
      have h : (1:R)=0 := by simpa only [Ω,Fin.cases_succ,Fin.addCases_right] using z
      grind only
    have co j : c 0*V (J 0) j+c 1*V (J 1) j=0 := by
      have h := congrFun cz j
      rw [awgn_coordinates_two] at h
      exact h
    have neq : J 0≠J 1 := fun e=>(by decide : (0:Fin 2)≠1) (Ji e)
    have lift : Function.Injective u := fun i j e=>Fin.ext (by
      have h:=congrArg (fun a : Fin ((2+f)+1)=>a.val) e
      change i.val+1=j.val+1 at h
      omega)
    have yn a : vF a≠0 := Fin.succ_ne_zero _
    have un a : u a≠0 := Fin.succ_ne_zero _
    have fy a b : u a≠vF b := by
      intro eq
      have h := congrArg (fun w : Fin ((2+f)+1)=>w.val) eq
      change a.val+1=2+b.val+1 at h
      have q:=a.isLt
      omega
    have finish a (z : R0.Ω=0) (az : (p a).weight=0)
        (opp : PositivePairCancellation R0.x (p a).val)
        (yu : ∀ b,dot (p a).val (y b)=0)
        (ku : ∀ b,b≠a→dot (p a).val (p b).val=0) :
        Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSixResidual base Z B.F (f+1) := by
      obtain ⟨r,rp,re⟩ := positive_pair_ratio opp
      let k := omitFamilyIndex a (0:Fin 1)
      have ka : k≠a := omitFamilyIndex_not a 0
      have ja : I a≠I k := fun e=>ka (ii e.symm)
      have rk : (B.k i+B.k (I a))+B.k (I k)=3 := by
        have t : ∀ u : Fin 2,u=0 ∨ u=1 := by decide
        obtain h|h := t a <;> obtain h'|h' := t k
        · exact (ka (h'.trans h.symm)).elim
        · rw [h,h'];omega
        · rw [h,h'];omega
        · exact (ka (h'.trans h.symm)).elim
      have ip := B.kpos i
      have ap := B.kpos (I a)
      have kp := B.kpos (I k)
      have dim : B.k i+1+B.k (I k)=3 := by omega
      have pair : B.k (I a)=1 := by omega
      exact R0.calibrated_retained_pair_without_guard_closes (I a) (I k) (Ne.symm (ni k)) ja dim
        (ku k ka) yu (Ne.symm (ni a)) pair iz r₀ rp₀ op₀ K0 z az r rp re sp yl
    have out (w : Fin ((2+f)+1)) (h₀ : J 0≠w) (h₁ : J 1≠w) : ∀ k,J k≠w := by
      have all : ∀ k : Fin 2,k=0 ∨ k=1 := by decide
      intro k
      rcases all k with rfl|rfl
      · exact h₀
      · exact h₁
    rcases sort (J 0) (Jz 0) with h₀|⟨b,h₀⟩ <;> rcases sort (J 1) (Jz 1) with h₁|⟨c',h₁⟩
    · exact (neq (h₀.trans h₁.symm)).elim
    · have z : R0.Ω=0 := by simpa only [h₀,Ω,Fin.cases_zero] using Jz 0
      have az : (p c').weight=0 := by simpa only [h₁,Ω,u,Fin.cases_succ,Fin.addCases_left] using Jz 1
      refine Or.inr (Or.inl (finish c' z az ⟨c 0,c 1,cp 0,cp 1,?_⟩ ?_ ?_))
      · intro j;simpa only [h₀,h₁,u,V,Fin.cases_zero,Fin.cases_succ,Fin.addCases_left] using co j
      · intro j
        have T := others (vF j) (out _ (fun eq=>yn j (eq.symm.trans h₀)) (fun eq=>fy c' j (h₁.symm.trans eq))) 1
        simpa only [h₁,u,vF,V,Fin.cases_succ,Fin.addCases_left,Fin.addCases_right] using T
      · intro b ne
        have T := others (u b) (out _ (fun eq=>un b (eq.symm.trans h₀)) (fun eq=>ne (lift (eq.symm.trans h₁)))) 1
        simpa only [h₁,u,V,Fin.cases_succ,Fin.addCases_left] using T
    · have z : R0.Ω=0 := by simpa only [h₁,Ω,Fin.cases_zero] using Jz 1
      have az : (p b).weight=0 := by simpa only [h₀,Ω,u,Fin.cases_succ,Fin.addCases_left] using Jz 0
      refine Or.inr (Or.inl (finish b z az ⟨c 1,c 0,cp 1,cp 0,?_⟩ ?_ ?_))
      · intro j
        have T := co j
        simp only [h₀,h₁,u,V,Fin.cases_zero,Fin.cases_succ,Fin.addCases_left] at T
        grind only
      · intro j
        have T := others (vF j) (out _ (fun eq=>fy b j (h₀.symm.trans eq)) (fun eq=>yn j (eq.symm.trans h₁))) 0
        simpa only [h₀,u,vF,V,Fin.cases_succ,Fin.addCases_left,Fin.addCases_right] using T
      · intro a ne
        have T := others (u a) (out _ (fun eq=>ne (lift (eq.symm.trans h₀))) (fun eq=>un a (eq.symm.trans h₁))) 0
        simpa only [h₀,u,V,Fin.cases_succ,Fin.addCases_left] using T
    · have ib : I b≠I c' := fun e=>neq (h₀.trans ((congrArg u (ii e)).trans h₁.symm))
      have bz : (p b).weight=0 := by simpa only [h₀,Ω,u,Fin.cases_succ,Fin.addCases_left] using Jz 0
      have cz : (p c').weight=0 := by simpa only [h₁,Ω,u,Fin.cases_succ,Fin.addCases_left] using Jz 1
      have cancel : PositivePairCancellation (p b).val (p c').val := ⟨c 0,c 1,cp 0,cp 1,fun a=>by
        simpa only [h₀,h₁,u,V,Fin.cases_succ,Fin.addCases_left] using co a⟩
      obtain ⟨r,rp,eq⟩ := positive_pair_ratio cancel
      exact Or.inr (Or.inr (Or.inl ⟨I b,I c',r,ib,bz,cz,rp,eq⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rel,J,c,Ji,Jz,cp,cz,bas,others,full rfl⟩))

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
