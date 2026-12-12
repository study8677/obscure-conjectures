import AWGNFourteenthLoneGuardHistoricalTripleTerminal
import AWGNFourteenthCalibratedOpposedLoneGuardComplete
import AWGNFourteenthLowOneGuardActiveRoutesSevenResidual
import AWGNFourteenthTwoGuardPredicates
import AWGNTwelfthMixedCircuitCanonicalSupports

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent joinVectors finSum)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 20000000 in
theorem FirstMixedGuardFamilyPacketSeven.lone_guard_after_activation_closure_or_original_pair {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} {H : LowOneGuardInitialActivationSevenResidual B i j d P y} {I : Fin 2→Fin B.q}
    (R0 : FirstMixedGuardFamilyPacketSeven H I) (ii : Function.Injective I)
    (ni : ∀ k,I k≠i)
    (rank : B.k i+(B.k (I 0)+B.k (I 1))=3)
    (iz : (P.cov i).pk.weight=0) (r₀ : R) (rp₀ : 0<r₀)
    (op₀ : ∀ a,(P.cov i).pk.val a+r₀*v (B.D d) a=0) (K0 : 0≤K)
    (guardOr : ∀ u,dot (v (B.D d)) (P.cov (I u)).pk.val=0)
    (guardY : ∀ u,dot (v (B.D d)) (y u)=0)
    (sp : ∀ t,0<s t) (yl : ∀ u a,RealConverges (fun t=>Z t (B.F u) a) (y u a)) :
    Nonempty (ThreeGroupSizedSubtargetWitness (fun D=>D∈base) Z B.F f) ∨
    (Nonempty (TwoMacroSubtargetWitness base Z B.F f) ∨ OneMacroTerminalSevenResidual base Z B.F f) ∨
    B.opposed_two_macros P := by
  rcases R0.lone_guard_after_activation_plane_sized_routes ii ni rank guardOr guardY sp yl with win|⟨rel,a,J,c,lo,hi,Ji,Jz,cp,cz,bas,others,_full⟩
  · exact Or.inl win
  let site : Fin 3→Fin ((2+f)+1) := Fin.cases 0 (fun u : Fin 2=>(Fin.castAdd f u).succ)
  let G : Fin ((2+f)+1)→R := Fin.cases R0.Ω (Fin.addCases (fun u=>(P.cov (I u)).pk.weight) (fun _ : Fin f=>1))
  have av (u : Fin ((2+f)+1)) (uz : G u=0) : ∃ k,site k=u := by
    revert uz
    refine Fin.cases (motive:=fun u=>G u=0→∃ k,site k=u) (fun _=>⟨0,rfl⟩) ?_ u
    intro u
    refine Fin.addCases (motive:=fun u=>G u.succ=0→∃ k,site k=u.succ) (fun k _=>⟨k.succ,rfl⟩) ?_ u
    intro k e
    have b : (1:R)=0 := by simpa only [G,Fin.cases_succ,Fin.addCases_right] using e
    grind only
  let lab i := Classical.choose (av (J i) (Jz i))
  have labE i : site (lab i)=J i := Classical.choose_spec (av (J i) (Jz i))
  have labI : Function.Injective lab := fun i j e=>Ji ((labE i).symm.trans ((congrArg site e).trans (labE j)))
  have up := fin_injective_length_le lab labI
  have aa : a=1 ∨ a=2 := by omega
  rcases aa with rfl|rfl
  · let p := fun l=>(P.cov (I l)).pk
    let V : Fin ((2+f)+1)→Fin (n+7)→R := Fin.cases R0.x (Fin.addCases (fun k=>(p k).val) y)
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
        Nonempty (TwoMacroSubtargetWitness base Z B.F f) ∨ OneMacroTerminalSevenResidual base Z B.F f := by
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
      exact Or.inr (Or.inr ⟨I b,I c',r,ib,bz,cz,rp,eq⟩)
  · have full : R0.loneGuardThreeMacroCircuit := ⟨rel,J,c,Ji,Jz,cp,cz,bas,others⟩
    exact Or.inr (Or.inl (Or.inr (R0.lone_guard_historical_triple_terminal ii ni rank guardOr K0 sp yl full)))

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
