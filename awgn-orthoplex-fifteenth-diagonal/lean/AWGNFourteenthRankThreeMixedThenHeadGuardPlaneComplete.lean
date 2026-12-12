import AWGNFourteenthHistoryDisjointCoverGuardWithRetainedCoverLineExact
import AWGNFourteenthHistoryDisjointPureWithSpareLineExact
import AWGNThreeEntryOneGuardPlanePair
import AWGNFourteenthHistoryAbsorbsGuardThenTwoCoversLine
import AWGNFourteenthHistoryOneCoverOpposedCoverGuardLineStageExact
import AWGNThreeEntryOneGuardPlaneTriangle
import AWGNFourteenthHistoryCoverOneGuardWithFamilyRetainedFullSpan
import AWGNAlignedDisjointSampledHistoryZeroHeadFullSpanExact
import AWGNSampledHistorySponsorExactClock
import AWGNFourteenthGuardTripleGeneralStage
import AWGNFourteenthHistoryCoversPlaneWithSelectedGuards
import AWGNFourteenthHistoryTwoCoversLineFullClosure
import AWGNFourteenthMixedPairHistoricalCross
import AWGNPreparedGuardSponsorRay
import AWGNFourteenthRankFivePurePairGuardLine
import AWGNFourteenthTwoRetainedTailPick
import AWGNFourteenthOneGuardHistoryGuardOpposed
import AWGNFourteenthHistoryCoversFullSpan

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 22000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_mixed_then_head_guard_plane_complete {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j₀ k l : Fin B.q) (ki : k≠i) (li : l≠i) (kl : k≠l)
    (g d b : Fin B.b) (dg₀ : d≠g) (bg₀ : b≠g) (bd₀ : b≠d)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : B.k i+(B.k k+B.k l)=3)
    (H : LowOneGuardInitialActivationSevenResidual B i j₀ g P y)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn H.stage P.W0 ω v σ)
    (xz : X.weight=0) (u : R) (up : 0<u) (opp : ∀ a,X.val a+u*v (B.D d) a=0)
    (iz : (P.cov i).pk.weight=0) (r : R) (rp : 0<r)
    (first : ∀ a,(P.cov i).pk.val a+r*v (B.D g) a=0)
    (gg : dot (v (B.D g)) (v (B.D d))=0)
    (gk : dot (v (B.D d)) (P.cov k).pk.val=0)
    (gl : dot (v (B.D d)) (P.cov l).pk.val=0)
    (gy : ∀ a,dot (v (B.D d)) (y a)=0)
    (gb : dot (v (B.D g)) (v (B.D b))=0)
    (db : dot (v (B.D d)) (v (B.D b))=0) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) := by
  obtain ⟨Kp⟩ := B.low_one_guard_initial_activation i k (Ne.symm ki) g P iz r rp first K0 sp y yl
  obtain ⟨Q⟩ := B.low_one_guard_initial_activation i l (Ne.symm li) g P iz r rp first K0 sp y yl
  let A := B.activatesOneSites i g
  let E := B.activatesOneProbes i g
  have da b : B.D d≠A b := Fin.addCases (motive:=fun b=>B.D d≠A b)
    (fun b=>by simpa only [A,activatesOneSites,Fin.addCases_left] using B.da d i b)
    (fun _=>by simpa only [A,activatesOneSites,Fin.addCases_right] using fun h=>dg₀ (B.di h)) b
  have eg a : dot (E a) (v (B.D d))=0 := Fin.addCases (motive:=fun a=>dot (E a) (v (B.D d))=0)
    (fun a=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_left] using B.ed i a.succ d)
    (fun _=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_right] using gg) a
  let Lc := H.stage
  let D := B.D d
  have mem := H.mem
  have inj := H.inj
  have di : CoordinateIndependent (fun _ : Fin 1=>v D) :=
    independent_injective_owner_subframe (fun d=>v (B.D d)) B.dd (fun _=>d) (fun _ _ _=>Subsingleton.elim _ _)
  have dp : 0<dot (v D) (v D) := by
    have non := AwgnFieldProjection.dot_self_nonneg (v D)
    apply Classical.byContradiction
    intro no
    have zz := AwgnFieldProjection.dot_self_eq_zero (v D) (by grind only)
    have e := di (fun _=>1) (fun a=>by
      change AwgnFieldProjection.finSum (fun _ : Fin 1=>(1:R)*v D a)=0
      simp only [zz a,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]) 0
    grind only
  have cancel : X.val=(fun a=> -(u*v D a)) :=
    funext fun a=>awgn_add_eq_zero_negative _ _ (opp a)
  obtain ⟨J,act,time⟩ := X.activateRemainingGuardOnSampledBaseSeven ss P.WL K0 sp mem inj
    H.pInd H.pW D (B.dm d) da (B.dz d) dp eg u up xz cancel P.iw P.iv
  let τ := fun t=>Lc.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences Lc.σ σ Lc.ss ss
  let L' := act.unbaseSixResidual (fr:=P.frame) τ ts
  let E' := joinVectors E (fun _ : Fin 1=>v D)
  let A' := appendReservedOwner A D
  have m' a : A' a∈base := Fin.addCases (motive:=fun a=>A' a∈base)
    (fun a=>by simpa only [A',append_reserved_owner_left] using mem a)
    (fun _=>by simpa only [A',append_reserved_owner_right] using B.dm d) a
  have i' : Function.Injective A' := append_reserved_owner_injective A D inj (fun a=>Ne.symm (da a))
  have sep U (old : ∀ a,U≠A a) (ud : U≠D) b : U≠A' b :=
    Fin.addCases (motive:=fun b=>U≠A' b)
      (fun b=>by simpa only [A',append_reserved_owner_left] using old b)
      (fun _=>by simpa only [A',append_reserved_owner_right] using ud) b
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have WD a : dot (P.W0 a) (v D)=0 := geom.2.1 _ (B.dm d) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm d)) a
  have mix (y : Fin (n+7)→R) (e : ∀ a,dot (E a) y=0) (g : dot (v D) y=0) a : dot (E' a) y=0 :=
    Fin.addCases (motive:=fun a=>dot (E' a) y=0)
      (fun a=>by simpa only [E',joinVectors,Fin.addCases_left] using e a)
      (fun _=>by simpa only [E',joinVectors,Fin.addCases_right] using g) a
  have wi := AwgnFieldProjection.independent_orthogonal_join E (fun _ : Fin 1=>v D) H.pInd di (fun a _=>eg a)
  have ww a b : dot (P.W0 a) (E' b)=0 := (dot_comm _ _).trans
    (mix _ (fun b=>(dot_comm _ _).trans (H.pW a b)) ((dot_comm _ _).trans (WD a)) b)
  let I := twoRetainedOwners k l
  let pick := twoRetainedTailPick B.k k l
  let T := fun a=>v (B.A (I (pick a).1) (pick a).2)
  let Q' := joinVectors E' T
  have jE a j : ∀ b,dot (E a) (v (B.A (I j) b))=0 :=
    Fin.cases (motive:=fun j=>∀ b,dot (E a) (v (B.A (I j) b))=0) (Kp.pTail a) (fun _=>Q.pTail a) j
  have qi : CoordinateIndependent Q' := AwgnFieldProjection.independent_orthogonal_join _ _ wi
    (B.two_retained_tail_pick_independent k l kl)
    (fun a b=>mix _ (fun a=>jE a (pick b).1 (pick b).2) ((dot_comm _ _).trans (B.ed _ (pick b).2 d)) a)
  have Tgeo := simplex_family_compact_pair_geometry (fun a=>B.k a+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a=>⟨I (pick a).1,(pick a).2⟩) id (fun t=>Nat.lt_succ_self t) (fun a=>(P.cov a).pk) y yl P.iw P.iv
  have wn U (um : U∈base) a : dot (P.W0 a) (v U)=0 := geom.2.1 _ um _ _
    (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ um) a
  have qw a b : dot (P.W0 a) (Q' b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (Q' b)=0)
    (fun b=>by simpa only [Q',joinVectors,Fin.addCases_left] using ww a b)
    (fun b=>by simpa only [Q',joinVectors,Fin.addCases_right,T] using wn _ (B.am _ (pick b).2) a) b
  have lift z (ex : ∀ a,dot (E' a) z=0) (tx : ∀ a,dot (T a) z=0) a : dot (Q' a) z=0 :=
    Fin.addCases (motive:=fun a=>dot (Q' a) z=0)
      (fun a=>by simpa only [Q',joinVectors,Fin.addCases_left] using ex a)
      (fun a=>by simpa only [Q',joinVectors,Fin.addCases_right] using tx a) a
  have ty a b : dot (T a) (y b)=0 :=
    by simpa only [T,Fin.addCases_right] using Tgeo.2.1 a (Fin.natAdd B.q b)
  have cp a j : dot (T a) (P.cov (I j)).pk.val=0 :=
    by simpa only [T,Fin.addCases_left] using Tgeo.2.1 a (Fin.castAdd f (I j))
  have cb a j : dot (E' a) (P.cov (I j)).pk.val=0 :=
    Fin.cases (motive:=fun j=>dot (E' a) (P.cov (I j)).pk.val=0)
      (mix _ Kp.pJ gk a) (fun _=>mix _ Q.pJ gl a) j
  have egb a : dot (E a) (v (B.D b))=0 := Fin.addCases (motive:=fun a=>dot (E a) (v (B.D b))=0)
    (fun a=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_left] using B.ed i a.succ b)
    (fun _=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_right] using gb) a
  have bd a : B.D b≠A a := Fin.addCases (motive:=fun a=>B.D b≠A a)
    (fun a=>by simpa only [A,activatesOneSites,Fin.addCases_left] using B.da b i a)
    (fun _=>by simpa only [A,activatesOneSites,Fin.addCases_right] using fun h=>bg₀ (B.di h)) a
  have kd u := sep _ (Kp.jdis u) (Ne.symm (B.da d k u))
  have ld u := sep _ (Q.jdis u) (Ne.symm (B.da d l u))
  have fd a := sep _ (H.fdis a) (Ne.symm (B.df d a))
  have jd j : ∀ u a,B.A (I j) u≠A' a :=
    Fin.cases (motive:=fun j=>∀ u a,B.A (I j) u≠A' a) kd (fun _=>ld) j
  rcases B.history_covers_plane_with_selected_guards I (twoRetainedOwners_injective kl) pick P sp y yl
    (by omega) L' m' i' jd fd (fun _ : Fin 1=>b) (fun _ _ _=>Subsingleton.elim _ _)
    (fun _=>sep _ bd (fun h=>bd₀ (B.di h))) qi qw
    (fun a b=>lift _ (fun a=>mix _ (H.pY · b) (gy b) a) (ty · b) a)
    (fun j=>lift _ (cb · j) (cp · j))
    (fun a _=>lift _ (mix _ egb db) (fun a=>B.ed _ (pick a).2 b) a) with w|⟨δ,ds,Y,pkt⟩
  · exact Or.inl (by simpa only [show 3+(1+f)-2=2+f by omega] using w)
  · have clock t : L'.σ t=H.stage.σ (σ (t+J)) := by change τ (act.σ t)=_;rw [time]
    obtain ⟨a,U,c,lo,hi,Ui,z,zp,dep,ind,ort,full⟩ := pkt
    by_cases e : a=1
    · subst a
      let M : Fin 3→Fin (n+7)→R := Fin.cases Y.val (fun j=>(P.cov (I j)).pk.val)
      let W : Fin 3→R := Fin.cases Y.weight (fun j=>(P.cov (I j)).pk.weight)
      let V : Fin 4→Fin (n+7)→R := Fin.addCases (motive:=fun _ : Fin (3+1)=>Fin (n+7)→R) M (fun _ : Fin 1=>v (B.D b))
      obtain ⟨a,b',ord,az,bz,r',rp',eq,ex,fy⟩ :=
        three_entry_one_guard_plane_pair M (fun _ : Fin 1=>v (B.D b)) W y U Ui c zp z dep ind ort
      have yE a b := mix _ (H.pY · b) (gy b) a
      have rE j a b : dot (E' a) (v (B.A (I j) b))=0 :=
        mix _ (fun a=>jE a j b) ((dot_comm _ _).trans (B.ed _ b d)) a
      have zE a := mix _ egb db a
      have bdis := sep _ bd (fun h=>bd₀ (B.di h))
      have pastCross {c e' : Nat} {M : Fin c→CentroidBlock m} {F : Fin e'→Fin (n+7)→R}
          (Stage : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame M F)
          (η : Nat→Nat) (es : StrictSteps η) (XX : HistoricalCompactOn Stage P.W0 ω v η)
          (χ : Nat→Nat) (hs : StrictSteps χ) (clk : ∀ t,L'.σ (δ (χ t))=Stage.σ (η t))
          (iM : ∀ a b,B.A i a≠M b) (gM : ∀ a,B.D g≠M a) (dM : ∀ a,B.D d≠M a)
          a : dot (E' a) XX.val=0 := by
        have ye := B.mixed_pair_historical_cross P i g iz r rp first Stage η es XX iM gM sp
        have aM a b : A a≠M b := Fin.addCases (motive:=fun a=>A a≠M b)
          (fun a=>by simpa only [A,activatesOneSites,Fin.addCases_left] using iM a b)
          (fun _=>by simpa only [A,activatesOneSites,Fin.addCases_right] using gM b) a
        let χ' := fun t=>δ (χ t)+J
        have hs' : StrictSteps χ' := fun t=>Nat.add_lt_add_right ((strict_steps_compose_sequences δ χ ds hs) t) J
        have yd := XX.noReturnFromHistoryOnExactClock X sp H.mem aM χ' hs'
          (fun t=>(clock (δ (χ t))).symm.trans (clk t)) (v D) u up xz cancel
          (XX.polar _ (B.dm d) dM (B.dz d))
        exact mix XX.val ye yd a
      by_cases ah : a=0
      · subst a
        have emit (j k' : Fin B.q) (ji : j≠i) (ki' : k'≠i) (jk : j≠k')
            (jD : ∀ u a,B.A j u≠A' a) (kD : ∀ u a,B.A k' u≠A' a)
            (jR : ∀ a u,dot (E' a) (v (B.A j u))=0) (kR : ∀ a u,dot (E' a) (v (B.A k' u))=0)
            (jp : ∀ a,dot (E' a) (P.cov j).pk.val=0) (kp : ∀ a,dot (E' a) (P.cov k').pk.val=0)
            (rank' : ((B.k i+1)+1+B.k j)+B.k k'=5)
            (jz : (P.cov j).pk.weight=0)
            (rel : ∀ a,Y.val a+r'*(P.cov j).pk.val a=0)
            (jkP : dot (P.cov j).pk.val (P.cov k').pk.val=0)
            (jb : dot (P.cov j).pk.val (v (B.D b))=0)
            (jy : ∀ a,dot (P.cov j).pk.val (y a)=0) :
            Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
            Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
            Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
          obtain ⟨Stage,ξ,ts',clk',mem,inj,sep',ei,ew,ey,ext,HK,HG,HT,cross⟩ :=
            B.history_one_cover_opposed_cover_guard_line_stage_exact j k' (Ne.symm jk) b P K0 sp y yl rank'
              L' m' i' jD kD bdis fd wi ww yE jR kR zE δ ds Y az jz r' rp' rel jkP jb jy jp kp (by
                intro η es U XX χ hs clk a
                let M' := B.activatesOneSites k' b
                have away Z' (k'Z : ∀ a,Z'≠B.A k' a) (bZ : Z'≠B.D b) a : Z'≠M' a :=
                  Fin.addCases (motive:=fun a=>Z'≠M' a)
                    (fun a=>by simpa only [M',activatesOneSites,Fin.addCases_left] using k'Z a)
                    (fun _=>by simpa only [M',activatesOneSites,Fin.addCases_right] using bZ) a
                exact pastCross U η es XX χ hs clk
                  (fun a=>away _ (B.dis i k' (Ne.symm ki') a) (Ne.symm (B.da b i a)))
                  (away _ (B.da g k') (fun h=>bg₀ (B.di h.symm)))
                  (away _ (B.da d k') (fun h=>bd₀ (B.di h.symm))) a)
          have raw a : dot (P.cov j).pk.val (v (B.A k' a))=0 := by
            have g := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
              B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
              (fun _ : Fin 1=>⟨k',a⟩) id (fun t=>Nat.lt_succ_self t) (fun u=>(P.cov u).pk) y yl P.iw P.iv
            exact (dot_comm _ _).trans (by simpa only [Fin.addCases_left] using g.2.1 0 (Fin.castAdd f j))
          exact B.history_one_cover_guard_line_closes_with_lineage k' i ki' b P K0 sp y yl (by omega)
            Stage mem inj (fun a=>sep' _ (fd a) (B.fa a j))
            (fun a=>sep' _ (kD a) (B.dis k' j (Ne.symm jk) a))
            (sep' _ bdis (B.da b j)) ei ew ey
            (fun a u=>ext _ (raw u) (HT · u) a) (ext _ jkP HK) (ext _ jb HG)
            (fun Stage η es XX χ hs clk=>cross η es Stage XX χ hs clk)
        have labels : b'=1∨b'=2∨b'=3 := by
          have hb' := b'.isLt
          have ord' : 0<b'.val := ord
          have h : b'.val=1∨b'.val=2∨b'.val=3 := by omega
          rcases h with h|h|h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Fin.ext h))
        rcases labels with rfl|rfl|rfl
        · have klP : dot (P.cov k).pk.val (P.cov l).pk.val=0 := (ex 2 (by decide) (by decide)).2
          have kbP : dot (P.cov k).pk.val (v (B.D b))=0 := (ex 3 (by decide) (by decide)).2
          rcases emit k l ki li kl kd ld (rE 0) (rE 1) (cb · 0) (cb · 1) (by omega)
            bz eq klP kbP (fun a=>(fy a).2) with w|w|w
          · exact Or.inr (Or.inr (Or.inr w))
          · exact Or.inr (Or.inl w)
          · exact Or.inr (Or.inr (Or.inl w))
        · have lkP : dot (P.cov l).pk.val (P.cov k).pk.val=0 := (ex 1 (by decide) (by decide)).2
          have lbP : dot (P.cov l).pk.val (v (B.D b))=0 := (ex 3 (by decide) (by decide)).2
          rcases emit l k li ki (Ne.symm kl) ld kd (rE 1) (rE 0) (cb · 1) (cb · 0) (by omega)
            bz eq lkP lbP (fun a=>(fy a).2) with w|w|w
          · exact Or.inr (Or.inr (Or.inr w))
          · exact Or.inr (Or.inl w)
          · exact Or.inr (Or.inr (Or.inl w))
        · rcases B.history_absorbs_guard_then_two_covers_line k l kl b P K0 sp y yl (by omega)
            L' m' i' fd kd bdis ld wi ww yE (rE 0) (rE 1) (cb · 0) (cb · 1) zE δ ds Y az r' rp' eq
            (ex 1 (by decide) (by decide)).2 (ex 2 (by decide) (by decide)).2 (fun a=>(fy a).2) (by
              intro U η es XX χ hs clk a
              let M' := B.opposedSites k l
              have away Z' (k'Z : ∀ a,Z'≠B.A k a) (lZ : ∀ a,Z'≠B.A l a) a : Z'≠M' a :=
                Fin.addCases (motive:=fun a=>Z'≠M' a)
                  (fun a=>by simpa only [M',opposedSites,Fin.addCases_left] using k'Z a)
                  (fun a=>by simpa only [M',opposedSites,Fin.addCases_right] using lZ a) a
              exact pastCross U η es XX χ hs clk
                (fun a=>away _ (B.dis i k (Ne.symm ki) a) (B.dis i l (Ne.symm li) a))
                (away _ (B.da g k) (B.da g l)) (away _ (B.da d k) (B.da d l)) a) with w|w
          · exact Or.inr (Or.inr (Or.inr (by simpa only [Nat.add_comm f 2] using w)))
          · exact Or.inr (Or.inr (Or.inl w))
      · by_cases bg : b'=3
        · subst b'
          have emit (j k' : Fin B.q) (ji : j≠i) (ki' : k'≠i) (jk : j≠k')
              (jD : ∀ a b,B.A j a≠A' b) (kD : ∀ a b,B.A k' a≠A' b)
              (jr : ∀ a u,dot (E' a) (v (B.A j u))=0)
              (kr : ∀ a u,dot (E' a) (v (B.A k' u))=0)
              (kp : ∀ a,dot (E' a) (P.cov k').pk.val=0)
              (rank' : (((B.k i+1)+1)+(B.k j+1))+B.k k'=6)
              (jz : (P.cov j).pk.weight=0) (rel : ∀ a,(P.cov j).pk.val a+r'*v (B.D b) a=0) :
              Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+2)) ∨
              Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
              Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
            let Ls := L'.alongSixResidual δ ds
            let N := B.activatesOneSites j b
            have away Z' (jZ : ∀ u,Z'≠B.A j u) (bZ : Z'≠B.D b) a : Z'≠N a :=
              Fin.addCases (motive:=fun a=>Z'≠N a)
                (fun a=>by simpa only [N,activatesOneSites,Fin.addCases_left] using jZ a)
                (fun _=>by simpa only [N,activatesOneSites,Fin.addCases_right] using bZ) a
            exact B.history_disjoint_cover_guard_with_retained_cover_line_exact j k' jk b P K0 sp y yl rank'
              Ls m' i' fd jD bdis kD wi ww yE jr zE kp (fun a u=>kr a u.succ) jz r' rp' rel (by
                intro Stage η es XX χ hs clk a
                exact pastCross Stage η es XX χ hs clk
                  (fun u=>away _ (B.dis i j (Ne.symm ji) u) (Ne.symm (B.da b i u)))
                  (away _ (B.da g j) (fun e=>bg₀ (B.di e.symm)))
                  (away _ (B.da d j) (fun e=>bd₀ (B.di e.symm))) a) (by
                intro Stage η es XX χ hs clk a
                let N' := entryJoin3 N (B.A k') (fun i : Fin 0=>Fin.elim0 i)
                have sep' U (uN : ∀ a,U≠N a) (uk : ∀ a,U≠B.A k' a) a : U≠N' a :=
                  Fin.addCases (motive:=fun a=>U≠N' a)
                    (fun a=>Fin.addCases (motive:=fun a=>U≠N' (Fin.castAdd 0 a))
                      (fun a=>by simpa only [N',entryJoin3_left] using uN a)
                      (fun a=>by simpa only [N',entryJoin3_middle] using uk a) a)
                    (fun a=>Fin.elim0 a) a
                exact pastCross Stage η es XX χ hs clk
                  (fun u=>sep' _ (away _ (B.dis i j (Ne.symm ji) u) (Ne.symm (B.da b i u))) (B.dis i k' (Ne.symm ki') u))
                  (sep' _ (away _ (B.da g j) (fun e=>bg₀ (B.di e.symm))) (B.da g k'))
                  (sep' _ (away _ (B.da d j) (fun e=>bd₀ (B.di e.symm))) (B.da d k')) a)
          have results : Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+2)) ∨
              Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
              Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
            rcases (by decide : ∀ a : Fin 3,a≠0→a=1∨a=2) a ah with rfl|rfl
            · exact emit k l ki li kl kd ld (rE 0) (rE 1) (cb · 1) (by omega) az eq
            · exact emit l k li ki (Ne.symm kl) ld kd (rE 1) (rE 0) (cb · 0) (by omega) az eq
          rcases results with w|w|w
          · exact Or.inr (Or.inr (Or.inr (by simpa only [Nat.add_comm f 2] using w)))
          · exact Or.inr (Or.inl w)
          · exact Or.inr (Or.inr (Or.inl w))
        · have forms : ∀ (a : Fin 3) (t : Fin 4),a≠0→t≠3→a.val<t.val→a=1∧t=2 := by decide
          obtain ⟨rfl,rfl⟩ := forms a b' ah bg ord
          have qg : dot (P.cov l).pk.val (v (B.D b))=0 := (ex 3 (by decide) (by decide)).2
          let Ls := L'.alongSixResidual δ ds
          rcases B.history_disjoint_pure_with_spare_line_exact k l kl b P K0 sp y yl (by omega)
            Ls m' i' fd kd ld bdis wi ww yE (rE 0) (rE 1) (cb · 1) zE az bz r' rp' eq qg (by
              intro Stage η es XX χ hs clk a
              let N := B.opposedSites k l
              have away U (uk : ∀ d,U≠B.A k d) (ul : ∀ d,U≠B.A l d) j : U≠N j :=
                Fin.addCases (motive:=fun j=>U≠N j)
                  (fun j=>by simpa only [N,opposedSites,Fin.addCases_left] using uk j)
                  (fun j=>by simpa only [N,opposedSites,Fin.addCases_right] using ul j) j
              exact pastCross Stage η es XX χ hs clk
                (fun a=>away _ (B.dis i k (Ne.symm ki) a) (B.dis i l (Ne.symm li) a))
                (away _ (B.da g k) (B.da g l)) (away _ (B.da d k) (B.da d l)) a) (by
              intro Stage η es XX χ hs clk a
              let N := B.opposedSites k l
              let N' := appendReservedOwner N (B.D b)
              have away U (uk : ∀ d,U≠B.A k d) (ul : ∀ d,U≠B.A l d) (ub : U≠B.D b) j : U≠N' j :=
                Fin.addCases (motive:=fun j=>U≠N' j)
                  (fun j=>by
                    simp only [N',append_reserved_owner_left]
                    exact Fin.addCases (motive:=fun a=>U≠N a)
                      (fun a=>by simpa only [N,opposedSites,Fin.addCases_left] using uk a)
                      (fun a=>by simpa only [N,opposedSites,Fin.addCases_right] using ul a) j)
                  (fun _=>by simpa only [N',append_reserved_owner_right] using ub) j
              exact pastCross Stage η es XX χ hs clk
                (fun a=>away _ (B.dis i k (Ne.symm ki) a) (B.dis i l (Ne.symm li) a) (Ne.symm (B.da b i a)))
                (away _ (B.da g k) (B.da g l) (fun e=>bg₀ (B.di e.symm)))
                (away _ (B.da d k) (B.da d l) (fun e=>bd₀ (B.di e.symm))) a) with w|w
          · exact Or.inr (Or.inr (Or.inr w))
          · exact Or.inr (Or.inr (Or.inl w))
    · have e2 : a=2 := by omega
      subst a
      let M : Fin 3→Fin (n+7)→R := Fin.cases Y.val (fun j=>(P.cov (I j)).pk.val)
      let W : Fin 3→R := Fin.cases Y.weight (fun j=>(P.cov (I j)).pk.weight)
      obtain ⟨a,c',e,ac',ea,ec',az,cz,ez,e0,yz,r',u',rp',up',eq,ind'⟩ :=
        three_entry_one_guard_plane_triangle M (v (B.D b)) W y U Ui c zp z dep ind ort (full rfl)
      have cases : ∀ a c' e : Fin 3,a.val<c'.val→e≠a→e≠c'→
          (a=0∧c'=1∧e=2)∨(a=0∧c'=2∧e=1)∨(a=1∧c'=2∧e=0) := by decide
      have er j a b : dot (E' a) (v (B.A (I j) b))=0 :=
        mix _ (fun a=>jE a j b) ((dot_comm _ _).trans (B.ed _ b d)) a
      have bg' := sep _ bd (fun h=>bd₀ (B.di h))
      have gy' a b : dot (E' a) (y b)=0 := mix _ (H.pY · b) (gy b) a
      have bz' a : dot (E' a) (v (B.D b))=0 := mix _ egb db a
      have y0 x a : dot x (y a)=0 := by rw [yz];exact AwgnFieldProjection.dot_zero_right _
      have emit (j k' : Fin B.q) (jk : j≠k')
          (jD : ∀ a b,B.A j a≠A' b) (kD : ∀ a b,B.A k' a≠A' b)
          (jR : ∀ a b,dot (E' a) (v (B.A j b))=0) (kR : ∀ a b,dot (E' a) (v (B.A k' b))=0)
          (jp : ∀ a,dot (E' a) (P.cov j).pk.val=0) (kp : ∀ a,dot (E' a) (P.cov k').pk.val=0)
          (rank' : ((B.k i+1)+1+B.k j)+B.k k'=5)
          (xz' : Y.weight=0) (jz' : (P.cov j).pk.weight=0) (k0 : (P.cov k').pk.val=(fun _=>0))
          (rel : ∀ a,Y.val a+r'*(P.cov j).pk.val a+u'*v (B.D b) a=0)
          (ind : CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D b)))) :
          Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) := by
        let I' : Fin 1→Fin B.q := fun _=>k'
        let pick' : Fin (B.k k')→Sigma (fun j : Fin 1=>Fin (B.k (I' j)+1)) := fun a=>⟨0,a.succ⟩
        have rel' : Y.val=(fun a=> -(r'*(P.cov j).pk.val a+coordinates (fun _ : Fin 1=>v (B.D b)) (fun _=>u') a)) := by
          funext a
          have h:=rel a
          simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
            AwgnFieldToolkit.add_zero]
          change Y.val a= -(r'*(P.cov j).pk.val a+u'*v (B.D b) a)
          grind only
        have zero x : dot x (P.cov k').pk.val=0 := by rw [k0];exact AwgnFieldProjection.dot_zero_right _
        exact B.history_cover_one_guard_with_family_retained_full_span I' (fun _ _ _=>Subsingleton.elim _ _) j
          (fun _=>jk) (fun _=>b) (fun _ _ _=>Subsingleton.elim _ _) pick' (B.tail_independent k') P K0 sp y yl
          rank' L' m' i' jD (fun _=>kD) (fun _=>bg') fd wi ww gy' jR (fun _=>kR) (fun a _=>bz' a)
          δ ds Y xz' jz' r' (fun _=>u') rp' (fun _=>up') rel' ind jp (fun _=>kp)
          (fun _=>zero _) (fun _ _=>zero _) (y0 _) (fun _=>y0 _)
      rcases cases a c' e ac' ea ec' with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
      · exact Or.inr (Or.inl (emit k l kl kd ld (er 0) (er 1) (cb · 0) (cb · 1) (by omega)
          az cz e0 eq ind'))
      · exact Or.inr (Or.inl (emit l k (Ne.symm kl) ld kd (er 1) (er 0) (cb · 1) (cb · 0) (by omega)
          az cz e0 eq ind'))
      · apply Or.inr;apply Or.inr;apply Or.inl
        let seq := fun t=>L'.σ (δ t)
        have seqs := strict_steps_compose_sequences L'.σ δ L'.ss ds
        let Ps := P.rebase seq seqs
        have ys a b : RealConverges (fun t=>Z (seq t) (B.F a) b) (y a b) :=
          limit_along_strict_steps _ _ (yl a b) seq seqs
        have tri : PositiveTripleCancellation (Ps.cov k).pk.val (Ps.cov l).pk.val (v (B.D b)) :=
          ⟨1,r',u',by grind only,rp',up',fun a=>by
            have h : (P.cov k).pk.val a+r'*(P.cov l).pk.val a+u'*v (B.D b) a=0 := eq a
            change 1*(P.cov k).pk.val a+r'*(P.cov l).pk.val a+u'*v (B.D b) a=0
            grind only⟩
        obtain ⟨DF,DW,lift,mg,mi,sepB,⟨Rstage⟩⟩ :=
          B.rank_guard_triple_general_stage Ps k l kl b az cz tri ind' K0 (fun t=>sp (seq t)) y ys
        let N := entryJoin3 (B.A k) (B.A l) (fun _ : Fin 1=>B.D b)
        have fN a := sepB _ (B.fa a k) (B.fa a l) (Ne.symm (B.df b a))
        have aN a n : A a≠N n := Fin.addCases (motive:=fun a=>A a≠N n)
          (fun (a : Fin (B.k i+1))=>by
            simpa only [A,activatesOneSites,Fin.addCases_left] using
              (sepB _ (B.dis i k (Ne.symm ki) a) (B.dis i l (Ne.symm li) a) (Ne.symm (B.da b i a)) n))
          (fun _=>by
            simpa only [A,activatesOneSites,Fin.addCases_right] using
              (sepB _ (B.da g k) (B.da g l) (fun e=>bg₀ (B.di e.symm)) n)) a
        have dN n : D≠N n := sepB _ (B.da d k) (B.da d l) (fun e=>bd₀ (B.di e.symm)) n
        have AN a n : A' a≠N n := Fin.addCases (motive:=fun a=>A' a≠N n)
          (fun a=>by simpa only [A',append_reserved_owner_left] using aN a n)
          (fun _=>by simpa only [A',append_reserved_owner_right] using dN n) a
        have ED a b' := (dot_comm _ _).trans (lift (E' a) ((dot_comm _ _).trans (cb a 1))
          ((dot_comm _ _).trans (bz' a)) (fun t=>(dot_comm _ _).trans (er 0 a t.succ))
          (fun t=>(dot_comm _ _).trans (er 1 a t.succ)) b')
        exact aligned_disjoint_sampled_history_zero_head_full_span_exact L' δ ds Y e0 Rstage (by omega) (by omega)
          m' i' mg mi (fun n a=>Ne.symm (AN a n)) B.F B.fm B.fi fd fN y yl (by omega)
          wi ww gy' DF DW (fun _ a=>y0 _ a) ED (by
            intro Stage η es XX χ hs clk a
            have ye := B.mixed_pair_historical_cross P i g iz r rp first Stage η es XX
              (fun a=>sepB _ (B.dis i k (Ne.symm ki) a) (B.dis i l (Ne.symm li) a) (Ne.symm (B.da b i a)))
              (sepB _ (B.da g k) (B.da g l) (fun e=>bg₀ (B.di e.symm))) sp
            let χ' := fun t=>δ (χ t)+J
            have hs' : StrictSteps χ' := fun t=>Nat.add_lt_add_right ((strict_steps_compose_sequences δ χ ds hs) t) J
            have yd := XX.noReturnFromHistoryOnExactClock X sp H.mem aN χ' hs'
              (fun t=>(clock (δ (χ t))).symm.trans (clk t)) (v D) u up xz cancel
              (XX.polar _ (B.dm d) dN (B.dz d))
            exact mix XX.val ye yd a) P.WL sp P.iw P.iv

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
