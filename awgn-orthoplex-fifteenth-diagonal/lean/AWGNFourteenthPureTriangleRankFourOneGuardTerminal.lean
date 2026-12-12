import AWGNFourteenthPureTriangleCalibratedStageCross
import AWGNFourteenthHistoryCoversLineWithGuard
import AWGNFourteenthHistoryAbsorbsGuardOneRetainedFullSpan
import AWGNFourteenthHistoryAndCoverGuardFullSpan

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 27000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.pure_triangle_rank_four_one_guard_terminal {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (I : Fin 3→Fin B.q) (Ii : Function.Injective I) (Iz : ∀ i,(P.cov (I i)).pk.weight=0)
    (c : Fin 3→R) (cp : ∀ i,0<c i) (cz : coordinates (fun i=>(P.cov (I i)).pk.val) c=(fun _=>0))
    (l : Fin B.q) (li : ∀ a,l≠I a) (d : Fin B.b)
    (rank : ((B.k (I 0)+B.k (I 1))+B.k (I 2))+B.k l=4)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (guard : ∀ a,dot (P.cov (I a)).pk.val (v (B.D d))=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  obtain ⟨E,EI,EW,EY,ET,EP,lift,ag,ai,fd,cd,⟨L⟩⟩ :=
    B.pure_triangle_calibrated_stage_cross_seven P I Ii Iz c cp cz K0 sp y yl
  let A := entryJoin3 (B.A (I 0)) (B.A (I 1)) (B.A (I 2))
  have da b : B.D d≠A b := by
    refine Fin.addCases (motive:=fun b=>B.D d≠A b) ?_ ?_ b
    · intro b
      refine Fin.addCases (motive:=fun b=>B.D d≠A (Fin.castAdd (B.k (I 2)+1) b)) ?_ ?_ b
      · intro b;simpa only [A,entryJoin3_left] using B.da d (I 0) b
      · intro b;simpa only [A,entryJoin3_middle] using B.da d (I 1) b
    · intro b;simpa only [A,entryJoin3_right] using B.da d (I 2) b
  have eg a : dot (E a) (v (B.D d))=0 := lift _ guard (fun a b=>B.ed (I a) b d) a
  let J : Fin 1→Fin B.q := fun _=>l
  let pick : Fin (B.k l)→Sigma (fun a : Fin 1=>Fin (B.k (J a)+1)) := fun a=>⟨0,a.succ⟩
  have Ji : Function.Injective J := fun _ _ _=>Subsingleton.elim _ _
  let T := fun a : Fin (B.k l)=>v (B.A l a.succ)
  let Q := joinVectors E T
  have qi : CoordinateIndependent Q :=
    AwgnFieldProjection.independent_orthogonal_join _ _ EI (B.tail_independent l) (fun a b=>ET l li a b.succ)
  have geom := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k l)=>⟨l,a.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have phy := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have tw a b : dot (P.W0 a) (T b)=0 := phy.2.1 _ (B.am l b.succ) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am l b.succ)) a
  have ty a b : dot (T a) (y b)=0 := by simpa only [T,Fin.addCases_right] using geom.2.1 a (Fin.natAdd B.q b)
  have tp a : dot (T a) (P.cov l).pk.val=0 := by simpa only [T,Fin.addCases_left] using geom.2.1 a (Fin.castAdd f l)
  have qw a b : dot (P.W0 a) (Q b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (Q b)=0)
    (fun b=>by simpa only [Q,joinVectors,Fin.addCases_left] using EW a b)
    (fun b=>by simpa only [Q,joinVectors,Fin.addCases_right] using tw a b) b
  have mix (x : Fin (n+7)→R) (ex : ∀ a,dot (E a) x=0) (tx : ∀ a,dot (T a) x=0) a : dot (Q a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (Q a) x=0)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using ex a)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using tx a) a
  have dim : (B.k (I 0)+B.k (I 1)+B.k (I 2)+1+1)+B.k l=6 := by omega
  rcases B.history_covers_line_with_guard J Ji pick P sp y yl dim L ag ai (fun _=>cd l li) fd d da qi qw
    (fun a b=>mix _ (EY · b) (ty · b) a) (fun _=>mix _ (EP l li) tp)
    (mix _ eg (fun a=>B.ed l a.succ d)) with win|⟨σ,ss,X,a,az,u,up,opp,ext,fy⟩
  · exact Or.inl (by simpa only [Nat.add_comm 2 f] using win)
  · rcases (by decide : ∀ a : Fin 2,a=0∨a=1) a with h0|h1
    · subst a
      exact Or.inr (Or.inl (B.history_absorbs_guard_one_retained_full_span l d P K0 sp y yl dim L ag ai fd
        (cd l li) da EI EW EY (ET l li) (EP l li) eg (ext 1 (by decide)).1 (fun a=>(fy a).1)
        σ ss X az u up opp))
    · subst a
      exact Or.inr (Or.inr (B.history_and_cover_guard_full_span l (I 0) (li 0) d P K0 sp y yl dim L
        (by omega) ag ai fd (cd l li) da EI EW EY (ET l li) eg σ ss X az u up opp (by
          intro L' δ ds Y t
          let M := B.activatesOneSites l d
          have apart i a b : B.A (I i) a≠M b := Fin.addCases
            (motive:=fun b=>B.A (I i) a≠M b)
            (fun b=>by simpa only [M,activatesOneSites,Fin.addCases_left] using B.dis (I i) l (Ne.symm (li i)) a b)
            (fun _=>by simpa only [M,activatesOneSites,Fin.addCases_right] using Ne.symm (B.da d (I i) a)) b
          let τ := fun t=>L'.σ (δ t)
          have ts : StrictSteps τ := strict_steps_compose_sequences L'.σ δ L'.ss ds
          have pol i : dot (P.cov (I i)).pk.val Y.val≤0 := by
            let p := (P.cov (I i)).pk
            have same : p.val=(fun a=> -((1:R)*(-p.val a))) := by funext a;grind only
            let S := (HistoricalGuardSponsor.ofCover p (B.am (I i)) sp (fun a=>-p.val a)
              1 (by grind only) (Iz i) same).along τ ts
            exact Y.polarOfDisjointCompactSponsor sp p.val S (apart i)
          have mm := positive_dependency_polar_is_orthogonal (fun i=>(P.cov (I i)).pk.val) c cp cz Y.val pol
          exact lift Y.val mm (fun a b=>Y.orthogonalPositiveCore _ (B.am (I a)) (B.az (I a))
            (apart a) (B.l (I a)) (B.lp (I a)) (B.lz (I a)) b) t)))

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
