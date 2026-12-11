import AWGNFourteenthGuardTripleGeneralStage
import AWGNFourteenthTwoRetainedTailPick
import AWGNFourteenthHistoryCoversLineWithGuard
import AWGNFourteenthHistoryAbsorbsGuardFamilyRetainedFullSpan
import AWGNFourteenthRankFourMixedThenDisjointGuardTriangleWithRetained

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 19000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.mixed_triangle_two_retained_one_guard_rank_four_terminal {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j l r : Fin B.q) (ij : i≠j) (lr : l≠r) (li : l≠i) (lj : l≠j) (ri : r≠i) (rj : r≠j)
    (d g₀ : Fin B.b) (gd : g₀≠d) (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (tri : PositiveTripleCancellation (P.cov i).pk.val (P.cov j).pk.val (v (B.D d)))
    (ind : CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D d))))
    (rank : (B.k i+B.k j)+(B.k l+B.k r)=4)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (qy : ∀ a,dot (P.cov j).pk.val (y a)=0)
    (dy : ∀ a,dot (v (B.D d)) (y a)=0)
    (ql : dot (P.cov j).pk.val (P.cov l).pk.val=0)
    (qr : dot (P.cov j).pk.val (P.cov r).pk.val=0)
    (dl : dot (v (B.D d)) (P.cov l).pk.val=0)
    (dr : dot (v (B.D d)) (P.cov r).pk.val=0)
    (qg : dot (P.cov j).pk.val (v (B.D g₀))=0) (dg : dot (v (B.D d)) (v (B.D g₀))=0) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (3+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
  obtain ⟨EI,EW,ext,ag,ai,sep,⟨L⟩⟩ :=
    B.rank_guard_triple_general_stage P i j ij d iz jz tri ind K0 sp y yl
  let E : Fin ((B.k i+B.k j)+1+1)→Fin (n+7)→R := Fin.cases (P.cov j).pk.val (Fin.cases (v (B.D d))
    (joinVectors (fun a : Fin (B.k i)=>v (B.A i a.succ)) (fun a : Fin (B.k j)=>v (B.A j a.succ))))
  let I := twoRetainedOwners l r
  let pick := twoRetainedTailPick B.k l r
  have Ii := twoRetainedOwners_injective lr
  have ti := B.two_retained_tail_pick_independent l r lr
  let T := fun a=>v (B.A (I (pick a).1) (pick a).2)
  have hi (a : Fin 2) : I a≠i := Fin.cases (motive:=fun a=>I a≠i) li (fun _=>ri) a
  have hj (a : Fin 2) : I a≠j := Fin.cases (motive:=fun a=>I a≠j) lj (fun _=>rj) a
  let G := fun (z : Fin B.q) (N : Nat) (picker : Fin N→Fin (B.k z+1))=>
    simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
      B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
      (fun a=>⟨z,picker a⟩) id (fun t=>Nat.lt_succ_self t) (fun u=>(P.cov u).pk) y yl P.iw P.iv
  have MC z a b : dot (v (B.A z a)) (P.cov b).pk.val=0 := by
    simpa only [Fin.addCases_left] using (G z 1 (fun _=>a)).2.1 0 (Fin.castAdd f b)
  have MY z a b : dot (v (B.A z a)) (y b)=0 := by
    simpa only [Fin.addCases_right] using (G z 1 (fun _=>a)).2.1 0 (Fin.natAdd B.q b)
  have et a b : dot (E a) (T b)=0 := ext (T b)
    ((dot_comm _ _).trans (MC (I (pick b).1) (pick b).2 j))
    ((dot_comm _ _).trans (B.ed _ (pick b).2 d))
    (fun t=>B.ao i (I (pick b).1) (Ne.symm (hi _)) t.succ (pick b).2)
    (fun t=>B.ao j (I (pick b).1) (Ne.symm (hj _)) t.succ (pick b).2) a
  let Q := joinVectors E T
  have QI : CoordinateIndependent Q := AwgnFieldProjection.independent_orthogonal_join _ _ EI ti et
  have phy := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have tw a b : dot (P.W0 a) (T b)=0 := phy.2.1 _ (B.am _ (pick b).2) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am _ (pick b).2)) a
  have qW a b : dot (P.W0 a) (Q b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (Q b)=0)
    (fun b=>by simpa only [Q,joinVectors,Fin.addCases_left] using EW a b)
    (fun b=>by simpa only [Q,joinVectors,Fin.addCases_right] using tw a b) b
  have qY a b : dot (Q a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (Q a) (y b)=0)
    (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using
      (ext (y b) (qy b) (dy b) (fun t=>MY i t.succ b) (fun t=>MY j t.succ b) a))
    (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right,T] using MY _ (pick a).2 b) a
  have qP (a : Fin 2) : dot (P.cov j).pk.val (P.cov (I a)).pk.val=0 :=
    Fin.cases (motive:=fun a=>dot (P.cov j).pk.val (P.cov (I a)).pk.val=0) ql (fun _=>qr) a
  have dP (a : Fin 2) : dot (v (B.D d)) (P.cov (I a)).pk.val=0 :=
    Fin.cases (motive:=fun a=>dot (v (B.D d)) (P.cov (I a)).pk.val=0) dl (fun _=>dr) a
  have qC a b : dot (Q b) (P.cov (I a)).pk.val=0 := Fin.addCases (motive:=fun b=>dot (Q b) (P.cov (I a)).pk.val=0)
    (fun b=>by simpa only [Q,joinVectors,Fin.addCases_left] using
      (ext (P.cov (I a)).pk.val (qP a) (dP a) (fun t=>MC i t.succ (I a)) (fun t=>MC j t.succ (I a)) b))
    (fun b=>by simpa only [Q,joinVectors,Fin.addCases_right,T] using MC _ (pick b).2 (I a)) b
  have fdis a := sep _ (B.fa a i) (B.fa a j) (Ne.symm (B.df d a))
  have cdis (a : Fin 2) (b : Fin (B.k (I a)+1)) :=
    sep _ (B.dis (I a) i (hi a) b) (B.dis (I a) j (hj a) b) (Ne.symm (B.da d (I a) b))
  have gdis := sep _ (B.da g₀ i) (B.da g₀ j) (fun h=>gd (B.di h))
  have eg a : dot (E a) (v (B.D g₀))=0 :=
    ext _ qg dg (fun t=>B.ed i t.succ g₀) (fun t=>B.ed j t.succ g₀) a
  have qg' a : dot (Q a) (v (B.D g₀))=0 :=
    Fin.addCases (motive:=fun a=>dot (Q a) (v (B.D g₀))=0)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using eg a)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right,T] using B.ed _ (pick a).2 g₀) a
  rcases B.history_covers_line_with_guard I Ii pick P sp y yl (by omega) L ag ai cdis fdis g₀ gdis QI qW qY qC qg'
    with win|⟨σ,ss,X,a,az,u,up,opp,faces,fin⟩
  · exact Or.inl win
  · apply Or.inr
    rcases (by decide : ∀ a : Fin 3,a=0∨a=1∨a=2) a with rfl|rfl|rfl
    · have eRaw (j' : Fin 2) a b : dot (E a) (v (B.A (I j') b))=0 := ext _
        ((dot_comm _ _).trans (MC (I j') b j)) ((dot_comm _ _).trans (B.ed _ b d))
        (fun t=>B.ao i (I j') (Ne.symm (hi j')) t.succ b)
        (fun t=>B.ao j (I j') (Ne.symm (hj j')) t.succ b) a
      have eY a b : dot (E a) (y b)=0 := ext _ (qy b) (dy b)
        (fun t=>MY i t.succ b) (fun t=>MY j t.succ b) a
      have eP (j' : Fin 2) a : dot (E a) (P.cov (I j')).pk.val=0 := ext _
        (qP j') (dP j') (fun t=>MC i t.succ (I j')) (fun t=>MC j t.succ (I j')) a
      exact B.history_absorbs_guard_family_retained_full_span I Ii g₀ pick ti P K0 sp y yl (by omega)
        L ag ai fdis cdis gdis EI EW eY eRaw eP eg
        (fun j'=>(faces j'.succ (Fin.succ_ne_zero j')).1) (fun a=>(fin a).1) σ ss X az u up opp
    · exact B.rank_four_mixed_then_disjoint_guard_triangle_with_retained l i j r (Ne.symm li) (Ne.symm lj) ij (Ne.symm lr)
        (Ne.symm ri) (Ne.symm rj) g₀ d (Ne.symm gd) (by omega) P K0 sp y yl az u up opp
        ((dot_comm _ _).trans dg) iz jz tri ind qy dy qr dr
    · exact B.rank_four_mixed_then_disjoint_guard_triangle_with_retained r i j l (Ne.symm ri) (Ne.symm rj) ij lr
        (Ne.symm li) (Ne.symm lj) g₀ d (Ne.symm gd) (by omega) P K0 sp y yl az u up opp
        ((dot_comm _ _).trans dg) iz jz tri ind qy dy ql dl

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
