import AWGNFourteenthLowOpposedInitialBlendSevenResidual
import AWGNTwoPreparedCompactDimTargets
import AWGNPositiveNonacuteTripleBasis
import AWGNEighthCoupledPhysicalLineFrame
import AWGNTwoMacroSubtargetWitness
import AWGNSimplexCoveringAsPrepared
import AWGNOneDimensionalOpposedCompact

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

def FourteenthOpposedInitialBlendSevenResidual.secondDivergent {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} (H : FourteenthOpposedInitialBlendSevenResidual B i j P y) (k : Fin B.q) : Prop :=
      ∃ (σ : Nat→Nat) (_ss : StrictSteps σ) (x : Fin (n+7)→R)
        (D : PreparedBlockCrossBudget (fun t=>P.W (σ t+H.J)) (fun t=>Z (σ t+H.J)) P.o
          (fun D=>D∈base) (fun t=>s (σ t+H.J)) K P.S (B.opposedSites i j) (fun t=>H.α (σ t))),
        let pr := fun t=>orthogonalResidual (fun u=>P.W (σ t+H.J) (D.p u)) (D.hp t)
          (coordinates (fun u=>Z (σ t+H.J) (B.opposedSites i j u)) (H.α (σ t)))
        let w := fun t=>compactSiteWeight (fun _ : Fin 1=>pr t) 0
        (P.cov k).pk.weight=0 ∧ RealConverges w 0 ∧ (∀ u,RealConverges (fun t=>w t*pr t u) (x u)) ∧
        (∀ u,RealConverges (fun t=>w t*orthogonalResidual (P.W (σ t+H.J))
          (P.frame.2.2.2.2.2.2.2.1 (σ t+H.J))
          (coordinates (fun u=>Z (σ t+H.J) (B.opposedSites i j u)) (H.α (σ t))) u) (x u)) ∧
        coordSize x=1 ∧
        (∃ r:R,0<r ∧ ∀ l,x l+r*(P.cov k).pk.val l=0) ∧
        (∀ i,dot (P.cov k).pk.val (y i)=0)

set_option maxHeartbeats 31000000 in
theorem FourteenthOpposedInitialBlendSevenResidual.three_low_opposed_first_compact {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} (_hq : B.q=3) (pairs : ∀ i,B.k i=1)
    {i j : Fin B.q} (_ij : i≠j)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} (H : FourteenthOpposedInitialBlendSevenResidual B i j P y)
    (k : Fin B.q) (ki : k≠i) (kj : k≠j) (sp : ∀ t,0<s t)
    (yl : ∀ u l,RealConverges (fun t=>Z t (B.F u) l) (y u l)) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f-1)) ∨
      H.secondDivergent k := by
  classical
  let A := B.opposedSites i j
  let C := B.A k
  let p := fun r=>(P.cov r).pk
  let good := fun D=>D∈base
  let E := B.opposedProbes i j (p j).val
  have dis u a : C u≠A a := by
    refine Fin.addCases (motive:=fun a=>C u≠A a) ?_ ?_ a
    · intro t
      simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_left,C] using B.dis k i ki u t
    · intro t
      simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_right,C] using B.dis k j kj u t
  let τ := fun t=>t+H.J
  have ts : StrictSteps τ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) H.J
  let Lτ := fun (U : Nat→R) (a : R) (L : RealConverges U a)=>limit_along_strict_steps U a L τ ts
  let Wτ := fun t=>P.W (τ t)
  let Zτ := fun t=>Z (τ t)
  let sτ := fun t=>s (τ t)
  let frame := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G τ ts P.frame
  obtain ⟨_,o,loc,po,oi,co,_,oh⟩ := selected_union_owner_frame Wτ frame.2.2.2.2.2.2.2.1 P.o A
    (fun u : Fin 0=>Fin.elim0 u) (fun u=>Fin.elim0 u)
  obtain ⟨σ,ss,Ω,x,wL,xL,xG,xM,xW,xE,pol,D,eq⟩ :=
    compact_prepared_merge_without_opponent Wτ P.W0 (fun u a=>Lτ _ _ (P.WL u a)) Zτ P.o good sτ K P.H P.Q P.S P.G
      (fun t=>sp (τ t)) frame A H.mem (fun _ _ h=>H.inj h) o loc oi po co oh H.α H.pos H.mass H.rate
      E v ω H.probe (fun D h=>Lτ _ _ (P.iw D h)) (fun D h a=>Lτ _ _ (P.iv D h a))
  let ρ := fun t=>τ (σ t)
  have rs : StrictSteps ρ := strict_steps_compose_sequences τ σ ts ss
  let Lρ := fun (U : Nat→R) (a : R) (L : RealConverges U a)=>limit_along_strict_steps U a L ρ rs
  let pr := fun t=>orthogonalResidual (fun u=>P.W (ρ t) (D.p u)) (D.hp t)
    (coordinates (fun u=>Z (ρ t) (A u)) (H.α (σ t)))
  let pr' := fun t=>orthogonalResidual (fun u=>Wτ (σ t) (o u)) (oh (σ t))
    (coordinates (fun u=>Zτ (σ t) (A u)) (H.α (σ t)))
  have PrE : pr=pr' := funext eq
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>pr t) 0
  have wp : RealConverges w Ω := by dsimp only [w];rw [PrE];exact wL
  have xp l : RealConverges (fun t=>w t*pr t l) (x l) := by dsimp only [w];rw [PrE];exact xL l
  let pc := (p k).rebase ρ rs
  let Q := pc.asPrepared (fun t=>sp (ρ t))
  have kpos := B.kpos k
  let idx : Fin (B.k k) := ⟨0,kpos⟩
  let tail := v (C idx.succ)
  have tpos : 0<dot tail tail := by
    apply Classical.byContradiction
    intro np
    have nn := AwgnFieldProjection.dot_self_nonneg tail
    have tzero := AwgnFieldProjection.dot_self_eq_zero tail (by grind only)
    let c : Fin (B.k k)→R := fun u=>if u=idx then 1 else 0
    have r0 l : finSum (fun u=>c u*v (C u.succ) l)=0 := by
      have zm : (fun u=>c u*v (C u.succ) l)=(fun _=>0) := by
        funext u
        by_cases he : u=idx
        · subst u;have H := tzero l;dsimp [tail] at H;rw [H,AwgnFieldToolkit.mul_zero]
        · simp only [c,he,ite_false,AwgnFieldToolkit.zero_mul]
      rw [zm,AwgnFieldProjection.finSum_zero]
    have F := B.tail_independent k c r0 idx
    simp only [c,ite_true] at F
    grind only
  have tE e : dot tail (E e)=0 := by
    refine Fin.cases (motive:=fun e=>dot tail (E e)=0) ?_ ?_ e
    · change dot (v (B.A k idx.succ)) (p j).val=0
      have geo := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
          B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
          (fun _ : Fin 1=>⟨k,idx.succ⟩) id (fun t=>Nat.lt_succ_self t) p y yl P.iw P.iv
      have G := geo.2.1 0 (Fin.castAdd f j)
      simpa only [Fin.addCases_left] using G
    · intro e
      refine Fin.addCases (motive:=fun e=>dot tail (E e.succ)=0) ?_ ?_ e
      · intro u
        simpa only [E,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ao k i ki idx.succ u.succ
      · intro u
        simpa only [E,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ao k j kj idx.succ u.succ
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have tW e : dot tail (P.W0 e)=0 := (dot_comm _ _).trans (geom.2.1 _ (B.am k idx.succ) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am k idx.succ)) e)
  let G := joinVectors P.W0 E
  let Head : Fin ((n+((B.k i+B.k j)+1))+1)→Fin (n+7)→R := Fin.cases tail G
  have Gi : CoordinateIndependent G := AwgnFieldProjection.independent_orthogonal_join _ _ geom.1 H.pInd H.pW
  have HInd : CoordinateIndependent Head := independent_orthogonal_cons tail G tpos Gi (fun u=>
    Fin.addCases (motive:=fun u=>dot tail (G u)=0)
      (fun w=>by simpa only [G,joinVectors,Fin.addCases_left] using tW w)
      (fun e=>by simpa only [G,joinVectors,Fin.addCases_right] using tE e) u)
  have tX : dot tail x=0 :=
    positive_dependency_polar_is_orthogonal (fun u=>v (C u)) (B.l k) (B.lp k) (B.lz k) x
      (fun u=>pol _ (B.am k u) (dis u) (B.az k u)) idx.succ
  have tY u : dot tail (y u)=0 :=
    positive_dependency_polar_is_orthogonal (fun u=>v (C u)) (B.l k) (B.lp k) (B.lz k) (y u)
      (fun a=>projected_polar_from_diverging_anchor (fun t=>Z t (C a)) (fun t=>Z t (B.F u))
        (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (C a)) 0) _ _ K
        (fun _=>le_of_lt (compact_weight_positive _ _)) (by simpa only [C,B.az] using P.iw _ (B.am k a))
        (P.iv _ (B.am k a)) (yl u)
        (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.am k a) (B.fm u) (Ne.symm (B.fa u k a)))) idx.succ
  have ort a (x : Fin (n+7)→R) (t : dot tail x=0) (w : ∀ i,dot (P.W0 i) x=0) (e : ∀ i,dot (E i) x=0) :
      dot (Head a) x=0 :=
    Fin.cases (motive:=fun a=>dot (Head a) x=0) t (fun a=>
      Fin.addCases (motive:=fun a=>dot (G a) x=0)
        (fun i=>by simpa only [G,joinVectors,Fin.addCases_left] using w i)
        (fun i=>by simpa only [G,joinVectors,Fin.addCases_right] using e i) a) a
  have dim : ((n+((B.k i+B.k j)+1))+1)+3=n+7 := by
    have ai := pairs i
    have aj := pairs j
    omega
  have res := two_prepared_compact_dim_targets dim Head HInd (fun t=>P.W (ρ t)) (fun t=>Z (ρ t)) P.o good
    (fun t=>s (ρ t)) K P.S (fun t=>sp (ρ t)) A C B.F (B.am k) B.fm
    dis H.fdis (fun i=>B.fa i k) (fun t=>H.α (σ t)) pc.α (fun t u=>le_of_lt (pc.ap t u)) pc.am D Q
    x (p k).val y Ω (p k).weight
    (fun a=>ort a _ tX xW xE)
    (fun a=>ort a _ ((p k).Aval idx.succ) (p k).Wval (fun e=>H.pOther e k ki kj))
    (fun a u=>ort a _ (tY u) (fun w=>geom.2.2 _ (B.fm u) _ (yl u) w) (fun e=>H.pY e u))
    xM (p k).mass
    (fun t i j ne=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (ρ t) _ _ (B.fm i) (B.fm j) (fun h=>ne (B.fi h)))
    wp pc.weightL xp pc.valL (fun u l=>Lρ _ _ (yl u l))
  rcases res with E'|⟨wz,kz,dep⟩
  · exact Or.inl ⟨⟨ρ,rs,_,_,A,C,by omega,by omega,H.mem,B.am k,dis,H.fdis,(fun i=>B.fa i k),
      (fun t=>H.α (σ t)),pc.α,(fun t u=>le_of_lt (H.pos (σ t) u)),(fun t u=>le_of_lt (pc.ap t u)),
      (fun t=>H.mass (σ t)),pc.am,(by simpa only [show 2+f-3=f-1 by omega] using E')⟩⟩
  · unfold FourteenthOpposedInitialBlendSevenResidual.secondDivergent
    have m1 : coordSize x=1 := by simpa only [wz,AwgnFieldToolkit.zero_add] using xM
    have xnz : ∃ l,x l≠0 := by
      apply Classical.byContradiction
      intro he
      have E : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>he ⟨j,h⟩))
      rw [E] at m1
      simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at m1
      grind only
    let V := fun t=>coordinates (fun u=>Z (ρ t) (C u)) (pc.α t)
    let VQ := fun t=>orthogonalResidual (fun i=>P.W (ρ t) (Q.p i)) (Q.hp t) (V t)
    let vQ := fun t=>compactSiteWeight (fun _ : Fin 1=>VQ t) 0
    have xy : dot x (p k).val≤0 :=
      normalized_relative_pair_score_nonpositive _ pr VQ w vQ K 0 0 x (p k).val
        (two_prepared_blocks_relative_score _ _ P.o good _ (fun t=>sp (ρ t)) K P.S A C (B.am k) dis
          (fun t=>H.α (σ t)) pc.α (fun t u=>le_of_lt (pc.ap t u)) pc.am D Q)
        (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
        (wz ▸ wp) (kz ▸ pc.weightL) (by rw [AwgnFieldToolkit.zero_mul]) xp pc.valL
    obtain ⟨coef,coefP,opp⟩ := dependent_nonzero_nonacute_pair_opposed x (p k).val xnz
      (physical_covering_val_nonzero_of_weight_zero (p k) kz) xy dep
    have yz u : dot (p k).val (y u)=0 := by
      have xp : dot x (y u)≤0 :=
        normalized_relative_pair_score_nonpositive _ pr (fun t=>Z (ρ t) (B.F u)) w (fun _=>1) K 0 1 x (y u)
          (D.external_relative _ (B.fm u) (H.fdis u))
          (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>by grind only)
          (wz ▸ wp) (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul]) xp
          (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using Lρ _ _ (yl u j))
      have yp : dot (p k).val (y u)≤0 :=
        normalized_relative_pair_score_nonpositive _ VQ (fun t=>Z (ρ t) (B.F u)) vQ (fun _=>1) K 0 1 (p k).val (y u)
          (Q.external_relative _ (B.fm u) (fun j=>B.fa u k j))
          (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>by grind only)
          (kz ▸ pc.weightL) (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul]) pc.valL
          (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using Lρ _ _ (yl u j))
      exact pair_opposite_polar_zero (y u) (p k).val x coef coefP
        (fun j=>by have H:=opp j;grind only)
        (by rw [dot_comm];exact yp) (by rw [dot_comm];exact xp)
    have XG u : RealConverges (fun t=>w t*orthogonalResidual (P.W (ρ t))
        (P.frame.2.2.2.2.2.2.2.1 (ρ t)) (coordinates (fun u=>Z (ρ t) (A u)) (H.α (σ t))) u) (x u) := by
      dsimp only [w];rw [PrE];exact xG u
    exact Or.inr ⟨σ,ss,x,D,kz,wz ▸ wp,xp,XG,m1,⟨coef,coefP,opp⟩,yz⟩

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
