import AWGNFourteenthHistoryDisjointCoverGuardWithRetainedFullSpanLineage
import AWGNFourteenthHistoryAbsorbsGuardFamilyRetainedFullSpan
import AWGNFourteenthTwoRetainedTailPick
import AWGNFourteenthHistoryCoversLineWithGuard
import AWGNFourteenthHistoryAbsorbsGuardOneRetainedFullSpan
import AWGNFourteenthHistoryAndCoverGuardFullSpan

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent joinVectors)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 20000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.history_two_covers_guard_line_full_closure {m n f h a e : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (l z : Fin B.q) (lz : l≠z) (d : Fin B.b)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : e+(B.k l+B.k z)=6)
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (ag : ∀ a,A a∈base) (ai : Function.Injective A)
    (fd : ∀ u a,B.F u≠A a) (ld : ∀ u a,B.A l u≠A a) (zd : ∀ u a,B.A z u≠A a) (da : ∀ a,B.D d≠A a)
    (ei : CoordinateIndependent E) (ew : ∀ a b,dot (P.W0 a) (E b)=0)
    (ey : ∀ a b,dot (E a) (y b)=0)
    (er : ∀ a b,dot (E a) (v (B.A l b))=0) (zr : ∀ a b,dot (E a) (v (B.A z b))=0)
    (ep : ∀ a,dot (E a) (P.cov l).pk.val=0) (zp : ∀ a,dot (E a) (P.cov z).pk.val=0)
    (eg : ∀ a,dot (E a) (v (B.D d))=0)
    (cross : ∀ k, k=l∨k=z → ∀ L' : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
      (B.activatesOneSites k d) (B.activatesOneProbes k d),
      ∀ (δ : Nat→Nat), StrictSteps δ → ∀ Y : HistoricalCompactOn L' P.W0 ω v δ,
      ∀ φ : Nat→Nat,StrictSteps φ → (∀ t,L'.σ (δ t)=L.σ (φ t)) →
      ∀ a,dot (E a) Y.val=0) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (3+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
  let J := twoRetainedOwners l z
  let pick := twoRetainedTailPick B.k l z
  have Ji := twoRetainedOwners_injective lz
  have ti := B.two_retained_tail_pick_independent l z lz
  let T := fun a=>v (B.A (J (pick a).1) (pick a).2)
  let Q := joinVectors E T
  have dis t : ∀ u a,B.A (J t) u≠A a :=
    Fin.cases (motive:=fun t=>∀ u a,B.A (J t) u≠A a) ld (fun _=>zd) t
  have raw t : ∀ a b,dot (E a) (v (B.A (J t) b))=0 :=
    Fin.cases (motive:=fun t=>∀ a b,dot (E a) (v (B.A (J t) b))=0) er (fun _=>zr) t
  have cov t : ∀ a,dot (E a) (P.cov (J t)).pk.val=0 :=
    Fin.cases (motive:=fun t=>∀ a,dot (E a) (P.cov (J t)).pk.val=0) ep (fun _=>zp) t
  have qi : CoordinateIndependent Q := AwgnFieldProjection.independent_orthogonal_join _ _ ei ti
    (fun a b=>raw (pick b).1 a (pick b).2)
  have geom := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a=>⟨J (pick a).1,(pick a).2⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have phy := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have tw a b : dot (P.W0 a) (T b)=0 := phy.2.1 _ (B.am _ (pick b).2) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am _ (pick b).2)) a
  have ty a b : dot (T a) (y b)=0 := by simpa only [T,Fin.addCases_right] using geom.2.1 a (Fin.natAdd B.q b)
  have tp a b : dot (T a) (P.cov b).pk.val=0 := by simpa only [T,Fin.addCases_left] using geom.2.1 a (Fin.castAdd f b)
  have qw a b : dot (P.W0 a) (Q b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (Q b)=0)
    (fun b=>by simpa only [Q,joinVectors,Fin.addCases_left] using ew a b)
    (fun b=>by simpa only [Q,joinVectors,Fin.addCases_right] using tw a b) b
  have mix (x : Fin (n+7)→R) (ex : ∀ a,dot (E a) x=0) (tx : ∀ a,dot (T a) x=0) a : dot (Q a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (Q a) x=0)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using ex a)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using tx a) a
  rcases B.history_covers_line_with_guard J Ji pick P sp y yl rank L ag ai dis fd d da qi qw
    (fun a b=>mix _ (ey · b) (ty · b) a) (fun a=>mix _ (cov a) (tp · (J a)))
    (mix _ eg (fun a=>B.ed _ (pick a).2 d)) with win|⟨σ,ss,X,a,az,u,up,opp,ext,fy⟩
  · exact Or.inl win
  · apply Or.inr
    rcases (by decide : ∀ a : Fin 3,a=0∨a=1∨a=2) a with rfl|rfl|rfl
    · exact B.history_absorbs_guard_family_retained_full_span J Ji d pick ti P K0 sp y yl rank L ag ai fd dis da ei ew ey raw cov eg
        (fun i=>(ext i.succ (Fin.succ_ne_zero _)).1) (fun a=>(fy a).1) σ ss X az u up opp
    · exact B.history_disjoint_cover_guard_with_retained_full_span_lineage l z lz d P K0 sp y yl (by omega)
        L ag fd ld da ei ew ey er eg zd zr zp σ ss X az u up opp (cross l (Or.inl rfl))
    · exact B.history_disjoint_cover_guard_with_retained_full_span_lineage z l (Ne.symm lz) d P K0 sp y yl (by omega)
        L ag fd zd da ei ew ey zr eg ld er ep σ ss X az u up opp (cross z (Or.inr rfl))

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
