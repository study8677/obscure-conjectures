import AWGNFourteenthLowOneGuardInitialActivationSevenResidual
import AWGNTwoPreparedOneGuardDimTargets
import AWGNTwoMacroSubtargetWitness
import AWGNSimplexCoveringAsPrepared
import AWGNFourteenthLowLastTwoGuardCensusSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

def LowOneGuardInitialActivationSevenResidual.secondGuardedDependence {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowOneGuardInitialActivationSevenResidual B i j d P y) (l : Fin B.b) : Prop :=
    ∃ (σ : Nat→Nat) (_ss : StrictSteps σ) (Ω : R) (x : Fin (n+7)→R)
      (D : PreparedBlockCrossBudget (fun t=>P.W (H.stage.σ (σ t))) (fun t=>Z (H.stage.σ (σ t))) P.o
        (fun D=>D∈base) (fun t=>s (H.stage.σ (σ t))) K P.S (B.activatesOneSites i d) (fun t=>H.stage.θ (σ t))),
      let ρ := fun t=>H.stage.σ (σ t)
      let U := fun t=>coordinates (fun u=>Z (ρ t) (B.activatesOneSites i d u)) (H.stage.θ (σ t))
      let pr := fun t=>orthogonalResidual (fun u=>P.W (ρ t) (D.p u)) (D.hp t) (U t)
      let w := fun t=>compactSiteWeight (fun _ : Fin 1=>pr t) 0
      Ω+coordSize x=1 ∧ RealConverges w Ω ∧ (∀ l,RealConverges (fun t=>w t*pr t l) (x l)) ∧
      (∀ l,RealConverges (fun t=>w t*orthogonalResidual (P.W (ρ t)) (P.frame.2.2.2.2.2.2.2.1 (ρ t)) (U t) l) (x l)) ∧
      (∀ a,dot (P.W0 a) x=0) ∧ (∀ a,dot (B.activatesOneProbes i d a) x=0) ∧
      (∀ a : Fin (B.k j),dot (v (B.A j a.succ)) x=0) ∧
      (∀ D,D∈base→(∀ u,D≠B.activatesOneSites i d u)→ω D=0→dot (v D) x≤0) ∧
      ∃ g a b : R,0≤g ∧ 0≤a ∧ 0≤b ∧ (0<a∨0<b) ∧ (0<a→Ω=0) ∧ (0<b→(P.cov j).pk.weight=0) ∧
        ∀ u,g*v (B.D l) u+a*x u+b*(P.cov j).pk.val u=0

set_option maxHeartbeats 38000000 in
theorem LowOneGuardInitialActivationSevenResidual.after_activation_with_spare_guard {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} (hq : B.q=2) (hb : B.b=2) (small : h≤6)
    {i j : Fin B.q} (ij : i≠j) {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowOneGuardInitialActivationSevenResidual B i j d P y) (l : Fin B.b) (dl : d≠l)
    (_iz : (P.cov i).pk.weight=0) (r : R) (rp : 0<r)
    (opp : ∀ u,(P.cov i).pk.val u+r*v (B.D d) u=0) (sp : ∀ t,0<s t)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+h-7)) ∨ H.secondGuardedDependence l := by
  classical
  let A := B.activatesOneSites i d
  let C := B.A j
  let E := B.activatesOneProbes i d
  let p := fun u=>(P.cov u).pk
  let good := fun D=>D∈base
  let τ := H.stage.σ
  have ts : StrictSteps τ := H.stage.ss
  let Lt := fun (u : Nat→R) (c : R) (H : RealConverges u c)=>limit_along_strict_steps u c H τ ts
  let Wτ := fun t=>P.W (τ t)
  let Zτ := fun t=>Z (τ t)
  let sτ := fun t=>s (τ t)
  let frτ := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G τ ts P.frame
  obtain ⟨_,o,loc,po,oi,co,_,oh⟩ := selected_union_owner_frame Wτ frτ.2.2.2.2.2.2.2.1 P.o A
    (fun u : Fin 0=>Fin.elim0 u) (fun u=>Fin.elim0 u)
  obtain ⟨σ,ss,Ω,x,wL,xL,xG,xM,xW,xE,pol,D,eq⟩ :=
    compact_prepared_merge_without_opponent Wτ P.W0 (fun u a=>Lt _ _ (P.WL u a)) Zτ P.o good sτ K P.H P.Q P.S P.G
      (fun t=>sp (τ t)) frτ A H.mem (fun _ _ h=>H.inj h) o loc oi po co oh H.stage.θ H.stage.tp H.stage.tm H.stage.rate
      E v ω H.stage.probe (fun D h=>Lt _ _ (P.iw D h)) (fun D h a=>Lt _ _ (P.iv D h a))
  let ρ := fun t=>τ (σ t)
  have rs := strict_steps_compose_sequences τ σ ts ss
  let Lρ := fun (u : Nat→R) (c : R) (H : RealConverges u c)=>limit_along_strict_steps u c H ρ rs
  let α := fun t=>H.stage.θ (σ t)
  let U := fun t=>coordinates (fun u=>Z (ρ t) (A u)) (α t)
  let pr := fun t=>orthogonalResidual (fun u=>P.W (ρ t) (D.p u)) (D.hp t) (U t)
  let pr' := fun t=>orthogonalResidual (fun u=>Wτ (σ t) (o u)) (oh (σ t)) (U t)
  have PrE : pr=pr' := funext eq
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>pr t) 0
  have wp : RealConverges w Ω := by dsimp only [w];rw [PrE];exact wL
  have xp l : RealConverges (fun t=>w t*pr t l) (x l) := by dsimp only [w];rw [PrE];exact xL l
  let pc := (p j).rebase ρ rs
  let Q := pc.asPrepared (fun t=>sp (ρ t))
  let T := fun u : Fin (B.k j)=>v (C u.succ)
  let G := joinVectors E T
  let Head := joinVectors P.W0 G
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have TW a b : dot (P.W0 a) (T b)=0 := geo.2.1 _ (B.am j b.succ) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am j b.succ)) a
  have GW a b : dot (P.W0 a) (G b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (G b)=0)
    (fun b=>by simpa only [G,joinVectors,Fin.addCases_left] using H.pW a b)
    (fun b=>by simpa only [G,joinVectors,Fin.addCases_right] using TW a b) b
  have GI : CoordinateIndependent G := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd (B.tail_independent j)
    (fun a b=>H.pTail a b.succ)
  have HI : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join _ _ geo.1 GI GW
  have ort a (l : Fin (n+7)→R) (w : ∀ b,dot (P.W0 b) l=0)
      (zp : ∀ b,dot (E b) l=0) (tp : ∀ b,dot (T b) l=0) : dot (Head a) l=0 :=
    Fin.addCases (motive:=fun a=>dot (Head a) l=0)
      (fun a=>by simpa only [Head,joinVectors,Fin.addCases_left] using w a)
      (fun a=>Fin.addCases (motive:=fun b=>dot (Head (Fin.natAdd n b)) l=0)
        (fun b=>by simpa only [Head,G,joinVectors,Fin.addCases_left,Fin.addCases_right] using zp b)
        (fun b=>by simpa only [Head,G,joinVectors,Fin.addCases_right] using tp b) a) a
  have tX u : dot (T u) x=0 := positive_dependency_polar_is_orthogonal (fun w=>v (C w))
    (B.l j) (B.lp j) (B.lz j) x (fun w=>pol _ (B.am j w) (H.jdis w) (B.az j w)) u.succ
  have tY b u : dot (T b) (y u)=0 :=
    positive_dependency_polar_is_orthogonal (fun a=>v (C a)) (B.l j) (B.lp j) (B.lz j) (y u)
      (fun a=>projected_polar_from_diverging_anchor (fun t=>Z t (C a)) (fun t=>Z t (B.F u))
        (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (C a)) 0) _ _ K
        (fun _=>le_of_lt (compact_weight_positive _ _)) (by simpa only [C,B.az] using P.iw _ (B.am j a))
        (P.iv _ (B.am j a)) (yl u)
        (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.am j a) (B.fm u) (Ne.symm (B.fa u j a)))) b.succ
  let D' := B.D l
  let gD' := fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D') 0
  have gl : RealConverges gD' 0 := B.dz l ▸ P.iw _ (B.dm l)
  have glp t : 0≤gD' t := le_of_lt (compact_weight_positive _ _)
  have gnov : ∀ u,D'≠A u := Fin.addCases (motive:=fun u=>D'≠A u)
    (fun u=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using B.da l i u)
    (fun _=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right,D'] using
      (show B.D l≠B.D d from fun e=>dl (B.di e.symm)))
  have gx : dot (v D') x≤0 := pol _ (B.dm l) gnov (B.dz l)
  have gj k : dot (p k).val (v D')≤0 := by
    let U := fun t=>coordinates (fun u=>Z t (B.A k u)) ((p k).α t)
    let Q := fun t=>orthogonalResidual (fun u=>P.W t ((p k).p u)) ((p k).h t) (U t)
    let q := fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0
    exact normalized_relative_pair_score_nonpositive _ Q (fun t=>Z t D') q gD' K (p k).weight 0 (p k).val (v D')
      (covering_simplex_external_relative (p k) D' (B.dm l) (B.da l k))
      (fun _=>le_of_lt (compact_weight_positive _ _)) glp (p k).weightL gl
      (by rw [AwgnFieldToolkit.mul_zero]) (p k).valL (P.iv _ (B.dm l))
  have gF u : dot (v D') (y u)≤0 :=
    projected_polar_from_diverging_anchor (fun t=>Z t D') (fun t=>Z t (B.F u)) gD' _ _ K
      glp gl (P.iv _ (B.dm l)) (yl u)
      (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.dm l) (B.fm u) (B.df l u))
  have dorth : dot (v (B.D d)) (v D')=0 := by
    have G : (p i).val=(fun u=>(-r)*v (B.D d) u) := by funext a;have H:=opp a;grind only
    have H := gj i
    rw [G,dot_scale_left_real] at H
    have HH : r*(-dot (v (B.D d)) (v D'))≤r*0 := by
      rw [AwgnFieldToolkit.mul_zero,show r*(-dot (v (B.D d)) (v D'))=(-r)*dot (v (B.D d)) (v D') by grind only]
      exact H
    have T := positive_scale_le_cancel rp HH
    have B := B.doff d l dl
    grind only
  have gn a : dot (Head a) (v D')=0 := ort a _
    (fun w=>geo.2.1 _ (B.dm l) _ _ glp (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm l)) w)
    (fun a=>Fin.addCases (motive:=fun u=>dot (E u) (v D')=0)
      (fun u=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using B.ed i u.succ l)
      (fun _=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using dorth) a)
    (fun u=>B.ed j u.succ l)
  have gnz : ∃ a,v D' a≠0 := by
    apply Classical.byContradiction
    intro no
    let c : Fin B.b→R := fun u=>if u=l then 1 else 0
    have ze a : finSum (fun u=>c u*v (B.D u) a)=0 := by
      have H : (fun u=>c u*v (B.D u) a)=(fun _=>0) := by
        funext u;by_cases e : u=l
        · subst u;have e : v D' a=0 := Classical.byContradiction (fun na=>no ⟨a,na⟩)
          change c l*v D' a=0;rw [e,AwgnFieldToolkit.mul_zero]
        · simp only [c,e,ite_false,AwgnFieldToolkit.zero_mul]
      rw [H,AwgnFieldProjection.finSum_zero]
    have E := B.dd c ze l
    simp only [c,ite_true] at E
    grind only
  let e := (B.k i+1)+B.k j
  let k := 7-(e+1)
  have co := B.two_tail_count hq i j ij
  have hsize := B.height_count
  have census := B.last_two_guard_census hq hb small
  have dim : (n+e)+(k+1)=n+7 := by dsimp [e,k];omega
  have key : 2+f-k=f+h-7 := by dsimp [e,k];omega
  have result := two_prepared_one_guard_compact_dim_targets dim Head HI (fun t=>P.W (ρ t)) (fun t=>Z (ρ t)) P.o good
    (fun t=>s (ρ t)) K P.S (fun t=>sp (ρ t)) A C B.F (B.am j) B.fm
    H.jdis H.fdis (fun i=>B.fa i j) α pc.α (fun t u=>le_of_lt (pc.ap t u)) pc.am D Q (v D') gn gnz x (p j).val y Ω (p j).weight
    (fun u=>ort u x xW xE tX)
    (fun u=>ort u _ (p j).Wval H.pJ (fun a=>(p j).Aval a.succ))
    (fun u b=>ort u _ (fun w=>geo.2.2 _ (B.fm b) _ (yl b) w) (fun e=>H.pY e b) (fun w=>tY w b))
    xM (p j).mass
    (fun t i j ne=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (ρ t) _ _ (B.fm i) (B.fm j) (fun h=>ne (B.fi h)))
    wp pc.weightL xp pc.valL (fun u l=>Lρ _ _ (yl u l)) gx (by rw [dot_comm];exact gj j) gF
  rcases result with terminal|dep
  · rw [key] at terminal
    exact Or.inl ⟨⟨ρ,rs,_,_,A,C,by omega,by omega,H.mem,B.am j,H.jdis,H.fdis,(fun i=>B.fa i j),α,pc.α,
      (fun t u=>le_of_lt (H.stage.tp (σ t) u)),(fun t u=>le_of_lt (pc.ap t u)),(fun t=>H.stage.tm (σ t)),pc.am,terminal⟩⟩
  · have xg l : RealConverges (fun t=>w t*orthogonalResidual (P.W (ρ t)) (P.frame.2.2.2.2.2.2.2.1 (ρ t)) (U t) l) (x l) := by
      dsimp only [w];rw [PrE];exact xG l
    exact Or.inr ⟨σ,ss,Ω,x,D,xM,wp,xp,xg,xW,xE,tX,pol,dep⟩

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
