import AWGNTwoGuardPlanePairKind
import AWGNFourPlaneCircuitRestrict
import AWGNFourteenthRankThreeThreeCoversThreeGuardsUntilTriangles
import AWGNFourteenthMixedTriangleThenPurePairFullSpan
import AWGNFourteenthGuardTripleGeneralStage
import AWGNFourteenthHistoryAbsorbsSelectedGuardsOneRetainedFullSpan
import AWGNFourteenthHistoryAndDisjointSelectedGuardFullSpan
import AWGNTwoEntryTwoGuardPlaneTriangle
import AWGNFourteenthGuardTriangleHistoricalCross

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 19000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_two_covers_one_guard_secondary_pair_kind {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j k : Fin B.q) (ij : i≠j) (ki : k≠i) (kj : k≠j)
    (d : Fin B.b) (G : Fin 2→Fin B.b) (Gi : Function.Injective G) (_gd : ∀ a,G a≠d) (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (tri : PositiveTripleCancellation (P.cov i).pk.val (P.cov j).pk.val (v (B.D d)))
    (ind : CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D d))))
    (rank : (B.k i+B.k j)+B.k k=3)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (_qy : ∀ a,dot (P.cov j).pk.val (y a)=0)
    (_dy : ∀ a,dot (v (B.D d)) (y a)=0)
    (qk : dot (P.cov j).pk.val (P.cov k).pk.val=0)
    (dk : dot (v (B.D d)) (P.cov k).pk.val=0)
    (qg : ∀ a,dot (P.cov j).pk.val (v (B.D (G a)))=0) (dg : ∀ a,dot (v (B.D d)) (v (B.D (G a)))=0) :
    ∀ (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (entryJoin3 (B.A i) (B.A j) (fun _ : Fin 1=>B.D d))
        (B.guardTriangleNormals P i j d)),
      ∀ (σ : Nat→Nat), ∀ (_ss : StrictSteps σ), ∀ (X : HistoricalCompactOn L P.W0 ω v σ),
      ∀ (J : Fin 2→Fin (2+(2+f))), Function.Injective J → ∀ c : Fin 2→R,(∀ a,0<c a) →
        let p : Fin 2→Fin (n+7)→R := Fin.cases X.val (fun _ : Fin 1=>(P.cov k).pk.val)
        let w : Fin 2→R := Fin.cases X.weight (fun _ : Fin 1=>(P.cov k).pk.weight)
        let V : Fin (2+(2+f))→Fin (n+7)→R := Fin.addCases p (Fin.addCases (fun t=>v (B.D (G t))) y)
        let wgt : Fin (2+(2+f))→R := Fin.addCases w (Fin.addCases (fun _ : Fin 2=>(0:R)) (fun _ : Fin f=>1))
        (∀ i,wgt (J i)=0) → coordinates (fun i=>V (J i)) c=(fun _=>0) →
        (∀ j,(∀ i,J i≠j)→∀ i,dot (V (J i)) (V j)=0) →
        ∃ t z : Fin 2,w t=0 ∧ ∃ r : R,0<r ∧ (∀ a,p t a+r*v (B.D (G z)) a=0) ∧
          (∀ a,a≠t→dot (v (B.D (G z))) (p a)=0) ∧
          (∀ a,a≠z→dot (v (B.D (G z))) (v (B.D (G a)))=0) ∧
          (∀ a,dot (v (B.D (G z))) (y a)=0) := by
  intro L σ ss X J Ji c cp p w V wgt iz' cz ort
  obtain ⟨EI,EW,ext,_ag,_ai,sep,_⟩ :=
    B.rank_guard_triple_general_stage P i j ij d iz jz tri ind K0 sp y yl
  let E := B.guardTriangleNormals P i j d
  let T (b : Fin (B.k k)) := v (B.A k b.succ)
  let Geo := fun (z : Fin B.q) (N : Nat) (picker : Fin N→Fin (B.k z+1))=>
    simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
      B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
      (fun a=>⟨z,picker a⟩) id (fun t=>Nat.lt_succ_self t) (fun u=>(P.cov u).pk) y yl P.iw P.iv
  have MC z a b : dot (v (B.A z a)) (P.cov b).pk.val=0 := by
    simpa only [Fin.addCases_left] using (Geo z 1 (fun _=>a)).2.1 0 (Fin.castAdd f b)
  have MY z a b : dot (v (B.A z a)) (y b)=0 := by
    simpa only [Fin.addCases_right] using (Geo z 1 (fun _=>a)).2.1 0 (Fin.natAdd B.q b)
  have et a b : dot (E a) (T b)=0 := ext (T b)
    ((dot_comm _ _).trans (MC k b.succ j))
    ((dot_comm _ _).trans (B.ed k b.succ d))
    (fun t=>B.ao i k (Ne.symm ki) t.succ b.succ)
    (fun t=>B.ao j k (Ne.symm kj) t.succ b.succ) a
  let Q := joinVectors E T
  have qi : CoordinateIndependent Q :=
    AwgnFieldProjection.independent_orthogonal_join _ _ EI (B.tail_independent k) et
  have phy := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have tw a b : dot (P.W0 a) (T b)=0 := phy.2.1 _ (B.am k b.succ) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am _ b.succ)) a
  have qw a b : dot (P.W0 a) (Q b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (Q b)=0)
    (fun b=>by simp only [Q,joinVectors,Fin.addCases_left]; exact EW a b)
    (fun b=>by simpa only [Q,joinVectors,Fin.addCases_right] using tw a b) b
  have lift x (e : ∀ a,dot (E a) x=0) (t : ∀ a,dot (T a) x=0) a : dot (Q a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (Q a) x=0)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using e a)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using t a) a
  have ck a : dot (Q a) (P.cov k).pk.val=0 := lift _
    (ext _ qk dk (fun t=>MC i t.succ k) (fun t=>MC j t.succ k))
    (fun t=>MC k t.succ k) a
  have cg a d' : dot (Q a) (v (B.D (G d')))=0 := lift _
    (ext _ (qg d') (dg d') (fun t=>B.ed i t.succ (G d')) (fun t=>B.ed j t.succ (G d')))
    (fun t=>B.ed k t.succ (G d')) a
  have cdis b := sep _ (B.dis k i ki b) (B.dis k j kj b) (Ne.symm (B.da d k b))
  let N₀ := joinVectors P.W0 Q
  have NI := AwgnFieldProjection.independent_orthogonal_join _ _ phy.1 qi qw
  have len : n+5=n+(((B.k i+B.k j)+1+1)+B.k k) := by omega
  let N := fun a : Fin (n+5)=>N₀ (Fin.cast len a)
  have Ni := independent_rows_cast len N₀ NI
  have norm z (w : ∀ a,dot (P.W0 a) z=0) (q : ∀ a,dot (Q a) z=0) a : dot (N a) z=0 :=
    Fin.addCases (motive:=fun a=>dot (N₀ a) z=0)
      (fun a=>by simpa only [N₀,joinVectors,Fin.addCases_left] using w a)
      (fun a=>by simpa only [N₀,joinVectors,Fin.addCases_right] using q a) (Fin.cast len a)
  have ct b : dot (T b) X.val=0 :=
    X.orthogonalPositiveCore (B.A k) (B.am k) (B.az k) cdis (B.l k) (B.lp k) (B.lz k) b.succ
  have XN a : dot (N a) X.val=0 := norm _ X.orthW (lift _ X.orthE ct) a
  have pN a t : dot (N a) (p t)=0 := Fin.cases (motive:=fun t=>dot (N a) (p t)=0) (XN a)
    (fun _=>norm _ (P.cov k).pk.Wval ck a) t
  have gn b a : dot (P.W0 a) (v (B.D (G b)))=0 :=
    phy.2.1 _ (B.dm (G b)) _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm (G b))) a
  have gN a b : dot (N a) (v (B.D (G b)))=0 := norm _ (gn b) (cg · b) a
  have xn (z : X.weight=0) : ∃ a,X.val a≠0 := by
    classical
    apply Classical.byContradiction
    intro no
    have h : X.val=(fun _=>0) := funext (fun a=>Classical.byContradiction (fun e=>no ⟨a,e⟩))
    have e := X.mass
    rw [z,h] at e
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at e
    grind only
  have pn t : w t=0→∃ a,p t a≠0 := Fin.cases (motive:=fun t=>w t=0→∃ a,p t a≠0)
    xn (fun _=>physical_covering_val_nonzero_of_weight_zero (P.cov k).pk) t
  -- Restrict the exact circuit to its four active labels; preserve all exterior orthogonality.
  let A : Fin 4→Fin (n+7)→R := Fin.addCases (motive:=fun _ : Fin (2+2)=>Fin (n+7)→R) p (fun b=>v (B.D (G b)))
  let wA : Fin 4→R := Fin.addCases (motive:=fun _ : Fin (2+2)=>R) w (fun _ : Fin 2=>0)
  let U : Fin 4→Fin (2+(2+f)) := Fin.addCases (motive:=fun _ : Fin (2+2)=>Fin (2+(2+f)))
    (Fin.castAdd (2+f)) (fun a=>Fin.natAdd 2 (Fin.castAdd f a))
  have Ua a : V (U a)=A a := Fin.addCases (motive:=fun a=>V (U a)=A a)
    (fun (a : Fin 2)=>by simp only [U,V,A,Fin.addCases_left])
    (fun (a : Fin 2)=>by simp only [U,V,A,Fin.addCases_right,Fin.addCases_left]) a
  have Uw a : wgt (U a)=wA a := Fin.addCases (motive:=fun a=>wgt (U a)=wA a)
    (fun (a : Fin 2)=>by simp only [U,wgt,wA,Fin.addCases_left])
    (fun (a : Fin 2)=>by simp only [U,wgt,wA,Fin.addCases_right,Fin.addCases_left]) a
  have pre i : wgt i=0→∃ a,i=U a :=
    Fin.addCases (motive:=fun i=>wgt i=0→∃ a,i=U a)
      (fun a _=>⟨Fin.castAdd 2 a,by simp only [U,Fin.addCases_left]⟩)
      (fun aa=>Fin.addCases (motive:=fun a=>wgt (Fin.natAdd 2 a)=0→∃ b,Fin.natAdd 2 a=U b)
        (fun a _=>⟨Fin.natAdd 2 a,by simp only [U,Fin.addCases_right]⟩) (fun a e=>by simp only [wgt,Fin.addCases_right] at e;grind only) aa) i
  obtain ⟨a,aa⟩ := pre (J 0) (iz' 0)
  obtain ⟨b,bb⟩ := pre (J 1) (iz' 1)
  have ne : a≠b := fun h=>(by decide : (0:Fin 2)≠1) (Ji (aa.trans ((congrArg U h).trans bb.symm)))
  have vu a : (U a).val=a.val := Fin.addCases (motive:=fun a=>(U a).val=a.val)
    (fun (a : Fin 2)=>by simp only [U,Fin.addCases_left];rfl)
    (fun (a : Fin 2)=>by simp only [U,Fin.addCases_right];rfl) a
  have ui : Function.Injective U := by
    intro a b e
    have h : (U a).val=(U b).val := congrArg Fin.val e
    exact Fin.ext ((vu a).symm.trans (h.trans (vu b)))
  obtain ⟨r,rp,rel⟩ := positive_two_support_opposed_ratio (fun a=>V (J a)) c cp cz
  have outs t (e0 : t≠U a) (e1 : t≠U b) j : dot (V (J j)) (V t)=0 := by
    have h z : J z≠t := by
      rcases (by decide : ∀ z : Fin 2,z=0∨z=1) z with rfl|rfl
      · exact fun e=>e0 (e.symm.trans aa)
      · exact fun e=>e1 (e.symm.trans bb)
    exact ort t h j
  have ex (z : Fin 4) (za : z≠a) (zb : z≠b) : dot (A a) (A z)=0 ∧ dot (A b) (A z)=0 := by
    exact ⟨by simpa only [aa,Ua] using outs (U z) (fun e=>za (ui e)) (fun e=>zb (ui e)) 0,
      by simpa only [bb,Ua] using outs (U z) (fun e=>za (ui e)) (fun e=>zb (ui e)) 1⟩
  have fyf z : dot (A a) (y z)=0 ∧ dot (A b) (y z)=0 := by
    have fo i : Fin.natAdd 2 (Fin.natAdd 2 z)≠U i := by
      intro e
      have h := congrArg (fun a : Fin (2+(2+f))=>a.val) e
      rw [vu] at h
      change 2+(2+z.val)=i.val at h
      have n:=i.isLt
      omega
    exact ⟨by simpa only [aa,Ua,V,Fin.addCases_right] using outs _ (fo a) (fo b) 0,
      by simpa only [bb,Ua,V,Fin.addCases_right] using outs _ (fo a) (fo b) 1⟩
  exact two_guard_plane_pair_kind N Ni p (fun b=>v (B.D (G b))) w y
    (independent_injective_owner_subframe _ B.dd G Gi) gN pN pn
    ⟨a,b,ne,by simpa only [aa,Uw] using iz' 0,by simpa only [bb,Uw] using iz' 1,
      r,rp,by simpa only [aa,bb,Ua] using rel,ex,fyf⟩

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
