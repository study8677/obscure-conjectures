import AWGNSixteenthTwoHistoryPlaneFreshTriangleTerminal
import AWGNSixteenthThreeHistoryResidualLinePacket
import AWGNSixteenthDisjointPlanePairSelection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

variable {m n f h : Nat} {base : List (CentroidBlock m)}
  {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+8)→R}
  {B : LowFamilyLabelsAnyResidual (n:=n) (f:=f) (zdim:=8) base ω v h}
  {Z : Nat→CentroidBlock m→Fin (n+8)→R} {s : Nat→R} {K : R}
  {P : VariableSimplexFrameAnyResidual (n:=n) (zdim:=8) (fun D=>D∈base) Z s K B.A ω v B.l}
  {y : Fin f→Fin (n+8)→R} {q d : Nat} {C : Fin q→Fin B.q} {D₀ : Fin d→Fin B.b}

set_option maxHeartbeats 33000000 in
theorem TwoHistoryPlanePacket.activate_disjoint_rank_one_pair_eight
    (J : TwoHistoryPlanePacket P (y:=y) C D₀)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (yl : ∀ i a,RealConverges (fun t=>Z t (B.F i) a) (y i a))
    (I : Fin (1+1)→Fin (B.q+B.b)) (Ii : Function.Injective I)
    (role : ∀ i,(∃ k,I i=Fin.castAdd B.b (C k))∨∃ k,I i=Fin.natAdd B.q (D₀ k))
    (iz : ∀ i,B.compactWeightsEight P (I i)=0)
    (β : R) (bp : 0<β)
    (bal : B.compactHeadsEight P (I 0)=(fun a=> -(β*B.compactHeadsEight P (I 1) a)))
    (sa : ∀ k u a,B.compactSites (I k) u≠J.A a)
    (sd : ∀ k u a,B.compactSites (I k) u≠J.D a)
    (pn : ∀ i,dot (J.N i) (B.compactHeadsEight P (I 1))=0)
    (px : dot (B.compactHeadsEight P (I 1)) J.X.val=0)
    (py : dot (B.compactHeadsEight P (I 1)) J.Y.val=0)
    {r : Nat} (U : Fin r→Fin q) (Ui : Function.Injective U)
    (keep : ∀ j i,I i≠Fin.castAdd B.b (C (U j)))
    (co : ∀ j,dot (B.compactHeadsEight P (I 1)) (P.cov (C (U j))).pk.val=0)
    (cy : ∀ j,dot (B.compactHeadsEight P (I 1)) (y j)=0)
    {d' : Nat} (U' : Fin d'→Fin d) (Ui' : Function.Injective U')
    (keep' : ∀ j i,I i≠Fin.natAdd B.q (D₀ (U' j)))
    (cd : ∀ j,dot (B.compactHeadsEight P (I 1)) (v (B.D (D₀ (U' j))))=0) :
    Nonempty (DependentSizedSubtargetWitness (((r+1)+1)+1+d') (fun D=>D∈base) Z B.F ((r+d'+2)+f)) ∨
    ∃ ρ : Nat→Nat,∃ rs : StrictSteps ρ,Nonempty
      (D16ThreeHistoryResidualLinePacket (P.rebase ρ rs) y (C ∘ U) (D₀ ∘ U')) := by
  let ρ t := J.La.σ (J.σ t)
  have ts : StrictSteps ρ := strict_steps_compose_sequences J.La.σ J.σ J.La.ss J.ss
  let Q := P.rebase ρ ts
  have ys i a := limit_along_strict_steps _ _ (yl i a) ρ ts
  let p := B.compactHeadsEight P (I 1)
  have pp : 0<dot p p := by
    obtain ⟨j,h⟩ := B.compact_head_weight_zero_nonzero_eight P (I 1) (iz 1)
    have n:=AwgnFieldProjection.dot_self_nonneg p
    apply Classical.byContradiction
    intro no
    exact h (AwgnFieldProjection.dot_self_eq_zero _ (by grind only) j)
  let Rv (i : Fin 1) := B.compactHeadsEight Q (I i.succ)
  have ri : CoordinateIndependent Rv := AwgnFieldProjection.orthogonal_independent _
    (fun i=>by have e : i=0 := Subsingleton.elim _ _;subst i;exact by have h:=pp;change dot p p≠0;grind only)
    (fun i j h=>(h (Subsingleton.elim _ _)).elim)
  have rb : coordinates Rv (fun _=>β)=(fun a=> -B.compactHeadsEight Q (I 0) a) := by
    funext a
    have b:=congrFun bal a
    change B.compactHeadsEight P (I 0) a= -(β*p a) at b
    unfold coordinates
    rw [AwgnFieldProjection.finSum_succ]
    rw [show (fun i : Fin 0=>β*Rv i.succ a)=(fun _=>0) from funext (fun i=>Fin.elim0 i)]
    rw [AwgnFieldProjection.finSum_zero]
    change β*p a+0= -B.compactHeadsEight P (I 0) a
    rw [b]
    grind only
  obtain ⟨T⟩ := B.activate_fresh_selected_compact_circuit_eight Q K0 (fun t=>sp (ρ t)) y ys I Ii iz
    (fun _=>β) (fun _=>bp) rb ri
  obtain ⟨σ,ss,⟨X⟩⟩ := T.L.compactOn_some Q.WL T.ag T.ai (fun t=>sp (ρ t)) ω v Q.iw Q.iv
  have aD a b : J.A a≠T.A b := by
    obtain ⟨i,u,e⟩ := T.own b
    rw [e]
    exact Ne.symm (sa i u a)
  have dD a b : J.D a≠T.A b := by
    obtain ⟨i,u,e⟩ := T.own b
    rw [e]
    exact Ne.symm (sd i u a)
  let X₀ := HistoricalCompactOn.unbaseSampledFrameEight (fr:=P.frame) ρ ts T.L X
  let σ₀ t := ρ (T.L.σ (σ t))
  have st₀ := strict_steps_compose_sequences ρ _ ts (strict_steps_compose_sequences T.L.σ σ T.L.ss ss)
  let tr : PhysicalCompactTrace P.frame T.A T.E P.W0 ω v σ₀ (fun t=>T.L.θ (σ t)) X.weight X.val :=
    ⟨X₀.block,X₀.limW,X₀.limV,X₀.global,X₀.mass,X₀.orthW,X₀.orthE,X₀.polar⟩
  have ax := J.crossE st₀ (fun t i=>AwgnFieldToolkit.le_of_lt (T.L.tp (σ t) i))
    (fun t=>T.L.tm (σ t)) tr aD
  have dx := J.crossF st₀ (fun t i=>AwgnFieldToolkit.le_of_lt (T.L.tp (σ t) i))
    (fun t=>T.L.tm (σ t)) tr dD
  obtain ⟨_,_,_,_,sepC⟩ := B.compactSites_geometry
  have apart k (out : ∀ j,I j≠Fin.castAdd B.b k) a b : B.A k a≠T.A b := by
    obtain ⟨j,u,e⟩ := T.own b
    rw [e]
    exact sepC _ _ (out j) _ _
  have tails k (a : Fin (B.k k)) : dot (v (B.A k a.succ)) X.val=0 := by
    by_cases h : ∃ i,I i=Fin.castAdd B.b k
    · obtain ⟨i,e⟩ := T.tailProbe k a h
      exact e ▸ X.orthE i
    · exact X.orthogonalPositiveCore _ (B.am k) (B.az k) (apart k (fun j e=>h ⟨j,e⟩)) (B.l k) (B.lp k) (B.lz k) a.succ
  have pX : dot p X.val=0 := by
    obtain ⟨i,e⟩ := T.rayProbe (0:Fin 1)
    change dot (B.compactHeadsEight Q (I (Fin.succ (0:Fin 1)))) X.val=0
    rw [←e]
    exact X.orthE i
  let N : Fin ((n+6)+1)→Fin (n+8)→R := Fin.cases p J.N
  have Ni : CoordinateIndependent N := independent_orthogonal_cons _ _ pp J.NI (fun i=>(dot_comm _ _).trans (pn i))
  have len : n+7=(n+6)+1 := by omega
  let Nh (i : Fin (n+7)) := N (Fin.cast len i)
  have lift x (p₀ : dot p x=0) (n₀ : ∀ j,dot (J.N j) x=0) i : dot (Nh i) x=0 :=
    Fin.cases (motive:=fun i=>dot (N i) x=0) p₀ n₀ (Fin.cast len i)
  let Lb := J.Lb.withExactScheduleSix J.La.σ J.tm
  let A₀ := J.La.exactSample J.σ J.ss
  let B₀ := Lb.exactSample J.σ J.ss
  let A₁ := A₀.alongSixResidual T.L.σ T.L.ss
  let B₁ := B₀.alongSixResidual T.L.σ T.L.ss
  have ae t : A₁.σ t=T.L.σ t := rfl
  have be t : B₁.σ t=T.L.σ t := rfl
  let τ₁ t := T.L.σ (σ t)
  have st₁ := strict_steps_compose_sequences T.L.σ σ T.L.ss ss
  let Ya := (J.X.exactSample J.ss).along τ₁ st₁
  let Yb := (J.Y.exactSample J.ss).along τ₁ st₁
  let A₂ : HistoricalCompactOn (A₁.withExactScheduleSix T.L.σ ae) P.W0 ω v σ :=
    ⟨Ya.weight,Ya.val,Ya.block,Ya.limW,Ya.limV,Ya.global,Ya.mass,Ya.orthW,Ya.orthE,Ya.polar⟩
  let B₂ : HistoricalCompactOn (B₁.withExactScheduleSix T.L.σ be) P.W0 ω v σ :=
    ⟨Yb.weight,Yb.val,Yb.block,Yb.limW,Yb.limV,Yb.global,Yb.mass,Yb.orthW,Yb.orthE,Yb.polar⟩

  let C' := C ∘ U
  let D' := D₀ ∘ U'
  have Ci : Function.Injective C' := fun _ _ e=>Ui (J.Ci e)
  have Di : Function.Injective D' := fun _ _ e=>Ui' (J.Di e)
  have sa' i j : B.D (D' i)≠T.A j := by
    obtain ⟨k,u,e⟩ := T.own j
    obtain ⟨_,_,sep,_,_⟩ := B.compactSites_geometry
    rw [e]
    have h := sep (I k) (Fin.natAdd B.q (D' i)) (keep' i k) u 0
    rw [B.compactRawSiteAllEight] at h
    exact Ne.symm h
  have nX := lift _ pX (J.absorb _ X.orthW ax dx tails)
  have nA := lift _ px J.nx
  have nB := lift _ py J.ny
  have nc i := lift _ (co i) (J.nc (U i))
  have nf i := lift _ (cy i) (J.nf i)
  have nd i := lift _ (cd i) (J.nd (U' i))
  have ni := independent_rows_cast len N Ni
  rcases B.three_histories_retained_family_given_normal_line_eight Q (fun t=>sp (ρ t)) y ys
    T.L A₁ ae B₁ be J.dg (fun a b=>Ne.symm (dD b a)) J.ad J.df
    T.ag J.ag (fun a b=>Ne.symm (aD b a)) J.af T.af σ ss X A₂ B₂
    C' Ci (fun i=>apart (C' i) (keep i)) (fun i=>J.ca (U i)) (fun i=>J.cd (U i))
    D' Di sa' (fun i=>J.da (U' i)) (fun i=>J.dd (U' i)) Nh ni nX nA nB nc nf nd with w|⟨pair,ext⟩
  · obtain ⟨w⟩ := w
    have e : (((r+1)+1)+1)+(d'+f)-1=(r+d'+2)+f := by omega
    exact Or.inl ⟨e ▸ w.unbaseSampled ρ ts⟩
  · have ray (j : Fin 1) : B.compactHeadsEight Q (I j.succ)=p := by
      have e : j=0 := Subsingleton.elim _ _
      subst j
      rfl
    have tailRole k (a : Fin (B.k k)) (hit : ∃ j,I j=Fin.castAdd B.b k) :
        (∀ i,dot (J.E i) (v (B.A k a.succ))=0) ∧ (∀ i,dot (J.F i) (v (B.A k a.succ))=0) := by
      obtain ⟨j,he⟩ := hit
      rcases role j with ⟨l,h⟩|⟨l,h⟩
      · have e : C l=k := Fin.ext (congrArg (fun i : Fin (B.q+B.b)=>i.val) (h.symm.trans he))
        subst k
        exact ⟨fun i=>J.probeETail l i a,fun i=>J.probeFTail l i a⟩
      · have h := congrArg Fin.val (h.symm.trans he)
        change B.q+(D₀ l).val=k.val at h
        have b:=k.isLt
        omega
    have eh : (∀ i,dot (J.E i) p=0) ∧ (∀ i,dot (J.F i) p=0) := by
      rcases role 1 with ⟨k,e⟩|⟨k,e⟩
      · exact ⟨fun i=>by simpa only [p,e,LowFamilyLabelsAnyResidual.compactHeadsEight,Fin.addCases_left] using J.probeECover k i,
          fun i=>by simpa only [p,e,LowFamilyLabelsAnyResidual.compactHeadsEight,Fin.addCases_left] using J.probeFCover k i⟩
      · exact ⟨fun i=>by simpa only [p,e,LowFamilyLabelsAnyResidual.compactHeadsEight,Fin.addCases_right] using J.probeERaw k i,
          fun i=>by simpa only [p,e,LowFamilyLabelsAnyResidual.compactHeadsEight,Fin.addCases_right] using J.probeFRaw k i⟩
    have jt i j : dot (T.E i) (J.E j)=0 := by
      rcases T.probeMem i with ⟨a,e⟩|⟨k,a,h,e⟩
      · rw [e,ray,dot_comm];exact eh.1 j
      · rw [e,dot_comm];exact (tailRole k a h).1 j
    have jf i j : dot (T.E i) (J.F j)=0 := by
      rcases T.probeMem i with ⟨a,e⟩|⟨k,a,h,e⟩
      · rw [e,ray,dot_comm];exact eh.2 j
      · rw [e,dot_comm];exact (tailRole k a h).2 j
    have pW i : dot (P.W0 i) p=0 := by
      rcases role 1 with ⟨k,e⟩|⟨k,e⟩
      · simpa only [p,e,LowFamilyLabelsAnyResidual.compactHeadsEight,Fin.addCases_left] using (P.cov (C k)).pk.Wval i
      · have h := (physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base)
          s K P.H P.Q P.S P.G P.frame).2.1 _ (B.dm (D₀ k)) _ _
          (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
          (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm (D₀ k))) i
        simpa only [p,e,LowFamilyLabelsAnyResidual.compactHeadsEight,Fin.addCases_right] using h
    have wT i j : dot (P.W0 i) (T.E j)=0 := by
      rcases T.probeMem j with ⟨a,e⟩|⟨k,a,_,e⟩
      · rw [e,ray];exact pW i
      · rw [e]
        exact (physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base)
          s K P.H P.Q P.S P.G P.frame).2.1 _ (B.am k a.succ) _ _
          (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
          (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am k a.succ)) i

    let geo (k : Fin B.q) (a : Fin (B.k k+1)) := simplex_family_compact_pair_geometry
      (fun i=>B.k i+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
      B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
      (fun _ : Fin 1=>⟨k,a⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
    have tailsT (i : Fin r) (j : Fin T.e) (a : Fin (B.k (C' i))) : dot (T.E j) (v (B.A (C' i) a.succ))=0 := by
      rcases T.probeMem j with ⟨w,e⟩|⟨k,b,⟨u,h⟩,e⟩
      · rw [e,ray,dot_comm]
        rcases role 1 with ⟨k,e⟩|⟨k,e⟩
        · have h := (geo (C' i) a.succ).2.1 0 (Fin.castAdd f (C k))
          change dot (v (B.A (C' i) a.succ)) p=0
          simpa only [p,e,LowFamilyLabelsAnyResidual.compactHeadsEight,Fin.addCases_left] using h
        · have h := B.ed (C' i) a.succ (D₀ k)
          change dot (v (B.A (C' i) a.succ)) p=0
          simpa only [p,e,LowFamilyLabelsAnyResidual.compactHeadsEight,Fin.addCases_right] using h
      · rw [e]
        exact B.ao k (C' i) (fun e=>keep i u (h.trans (congrArg (Fin.castAdd B.b) e))) b.succ a.succ
    have conT i j : dot (T.E j) (P.cov (C' i)).pk.val=0 := by
      rcases T.probeMem j with ⟨a,e⟩|⟨k,a,_,e⟩
      · rw [e,ray];exact co i
      · rw [e]
        change dot (v (B.A k a.succ)) (P.cov (C' i)).pk.val=0
        simpa only [Fin.addCases_left] using (geo k a.succ).2.1 0 (Fin.castAdd f (C' i))
    have rawT i j : dot (T.E j) (v (B.D (D' i)))=0 := by
      rcases T.probeMem j with ⟨a,e⟩|⟨k,a,_,e⟩
      · rw [e,ray];exact cd i
      · rw [e];exact B.ed k a.succ (D' i)
    let ar : Fin 3→Nat := Fin.cases T.a (Fin.cases J.a (fun _=>J.b))
    let er : Fin 3→Nat := Fin.cases T.e (Fin.cases J.e (fun _=>J.er))
    let A (i : Fin 3) : Fin (ar i+1)→CentroidBlock m :=
      Fin.cases (motive:=fun i=>Fin (ar i+1)→CentroidBlock m) T.A
        (Fin.cases (motive:=fun i=>Fin (ar i.succ+1)→CentroidBlock m) J.A (fun _=>J.D)) i
    let E (i : Fin 3) : Fin (er i)→Fin (n+8)→R :=
      Fin.cases (motive:=fun i=>Fin (er i)→Fin (n+8)→R) T.E
        (Fin.cases (motive:=fun i=>Fin (er i.succ)→Fin (n+8)→R) J.E (fun _=>J.F)) i
    let L (i : Fin 3) : ActivatedSimplexGuards Q.W (fun t=>Z (ρ t)) P.o (fun D=>D∈base)
        (fun t=>s (ρ t)) K P.H P.Q P.S P.G Q.frame (A i) (E i) :=
      Fin.cases (motive:=fun i=>ActivatedSimplexGuards Q.W (fun t=>Z (ρ t)) P.o (fun D=>D∈base)
        (fun t=>s (ρ t)) K P.H P.Q P.S P.G Q.frame (A i) (E i)) T.L
        (Fin.cases (motive:=fun i=>ActivatedSimplexGuards Q.W (fun t=>Z (ρ t)) P.o (fun D=>D∈base)
          (fun t=>s (ρ t)) K P.H P.Q P.S P.G Q.frame (A i.succ) (E i.succ))
          (A₁.withExactScheduleSix T.L.σ ae) (fun _=>B₁.withExactScheduleSix T.L.σ be)) i
    let Xs (i : Fin 3) : HistoricalCompactOn (L i) P.W0 ω v σ :=
      Fin.cases (motive:=fun i=>HistoricalCompactOn (L i) P.W0 ω v σ) X
        (Fin.cases (motive:=fun i=>HistoricalCompactOn (L i.succ) P.W0 ω v σ) A₂ (fun _=>B₂)) i
    have time i t : (L i).σ t=T.L.σ t := by
      rcases (by decide : ∀ i : Fin 3,i=0∨i=1∨i=2) i with rfl|rfl|rfl <;> rfl
    have ca (i : Fin r) (j : Fin 3) (a : Fin (B.k (C' i)+1)) (t : Fin (ar j+1)) :
        B.A (C' i) a≠A j t := by
      rcases (by decide : ∀ i : Fin 3,i=0∨i=1∨i=2) j with rfl|rfl|rfl
      · exact apart (C' i) (keep i) a t
      · exact J.ca (U i) a t
      · exact J.cd (U i) a t
    have sep i j (h : i≠j) a b : A i a≠A j b := by
      rcases (by decide : ∀ i : Fin 3,i=0∨i=1∨i=2) i with rfl|rfl|rfl <;>
        rcases (by decide : ∀ i : Fin 3,i=0∨i=1∨i=2) j with rfl|rfl|rfl
      · exact (h rfl).elim
      · exact Ne.symm (aD b a)
      · exact Ne.symm (dD b a)
      · exact aD a b
      · exact (h rfl).elim
      · exact J.ad a b
      · exact dD a b
      · exact Ne.symm (J.ad b a)
      · exact (h rfl).elim
    have ep i j (h : i≠j) a b : dot (E i a) (E j b)=0 := by
      rcases (by decide : ∀ i : Fin 3,i=0∨i=1∨i=2) i with rfl|rfl|rfl <;>
        rcases (by decide : ∀ i : Fin 3,i=0∨i=1∨i=2) j with rfl|rfl|rfl
      · exact (h rfl).elim
      · exact jt a b
      · exact jf a b
      · exact (dot_comm _ _).trans (jt b a)
      · exact (h rfl).elim
      · exact J.probeEF a b
      · exact (dot_comm _ _).trans (jf b a)
      · exact (dot_comm _ _).trans (J.probeEF b a)
      · exact (h rfl).elim
    have prot k : (∀ a j b,B.A k a≠A j b) ∨
        (∀ a : Fin (B.k k),∃ j i,E j i=v (B.A k a.succ)) := by
      by_cases h : ∃ j,I j=Fin.castAdd B.b k
      · right
        intro a
        obtain ⟨i,e⟩ := T.tailProbe k a h
        exact ⟨0,i,e⟩
      · rcases J.protect k with ⟨l,r⟩|f
        · left
          intro a j b
          rcases (by decide : ∀ i : Fin 3,i=0∨i=1∨i=2) j with rfl|rfl|rfl
          · exact apart k (fun j e=>h ⟨j,e⟩) a b
          · exact l a b
          · exact r a b
        · right
          intro a
          rcases f a with ⟨i,e⟩|⟨i,e⟩
          · exact ⟨1,i,e⟩
          · exact ⟨2,i,e⟩
    have carry x (wx : ∀ i,dot (P.W0 i) x=0) (e : ∀ j i,dot (E j i) x=0)
        (tx : ∀ k (a : Fin (B.k k)),dot (v (B.A k a.succ)) x=0) :
        ∀ i,dot (Nh i) x=0 := by
      obtain ⟨j,hj⟩ := T.rayProbe (0:Fin 1)
      exact lift _ ((hj.trans (ray 0)) ▸ e 0 j) (J.absorb _ wx (e 1) (e 2) tx)
    let c : Fin 2→R := Fin.cases 1 (fun _=>β)
    have cp (i : Fin 2) : 0<c i := Fin.cases (motive:=fun i=>0<c i) (by change (0:R)<1; grind only) (fun _=>bp) i
    have bsum : coordinates (fun i=>B.compactHeadsEight Q (I i)) c=(fun _=>0) := by
      funext a
      unfold coordinates
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ]
      rw [show (fun i : Fin 0=>c i.succ.succ*B.compactHeadsEight Q (I i.succ.succ) a)=(fun _=>0)
        from funext (fun i=>Fin.elim0 i), AwgnFieldProjection.finSum_zero]
      have h:=congrFun bal a
      change B.compactHeadsEight P (I 0) a= -(β*p a) at h
      change 1*B.compactHeadsEight P (I 0) a+(β*p a+0)=0
      grind only

    have kc i {a b : Nat} {M : Fin a→CentroidBlock m} {G : Fin b→Fin (n+8)→R}
        {δ : Nat→Nat} (ds : StrictSteps δ) {α : Nat→Fin a→R}
        (hp : ∀ t i,0≤α t i) (hm : ∀ t,finSum (α t)=1) {w : R} {x : Fin (n+8)→R}
        (tr : PhysicalCompactTrace Q.frame M G P.W0 ω v δ α w x) (off : ∀ a b,A i a≠M b) a :
        dot (E i a) x=0 := by
      let tr' : PhysicalCompactTrace P.frame M G P.W0 ω v (fun t=>ρ (δ t)) α w x :=
        ⟨tr.block,tr.limW,tr.limV,tr.global,tr.mass,tr.orthW,tr.orthE,tr.polar⟩
      have st := strict_steps_compose_sequences ρ δ ts ds
      rcases (by decide : ∀ i : Fin 3,i=0∨i=1∨i=2) i with rfl|rfl|rfl
      · exact T.probe_cross_of_disjoint_trace_eight iz c cp bsum (fun t=>sp (ρ t)) ds hp hm tr off a
      · exact J.crossE st hp hm tr' off a
      · exact J.crossF st hp hm tr' off a
    refine Or.inr ⟨ρ,ts,⟨{
      ar:=ar, er:=er, A:=A, E:=E, L:=L, time:=fun i j t=>(time j t).trans (time i t).symm,
      σ:=σ, ss:=ss, X:=Xs, ag:=?_, ai:=?_, sep:=sep, ca:=ca, da:=?_, fa:=?_, Ci:=Ci, Di:=Di,
      ei:=?_, ee:=ep, ew:=?_, ec:=?_, ed:=?_, et:=?_, cross:=?_, protect:=prot, N:=Nh, NI:=ni, nX:=?_, nY:=nf, nC:=nc, nD:=nd,
      absorb:=carry, pair:=pair, exterior:=ext }⟩⟩
    · intro i a
      rcases (by decide : ∀ i : Fin 3,i=0∨i=1∨i=2) i with rfl|rfl|rfl
      · exact T.ag a
      · exact J.ag a
      · exact J.dg a
    · intro i
      rcases (by decide : ∀ i : Fin 3,i=0∨i=1∨i=2) i with rfl|rfl|rfl
      · exact T.ai
      · exact J.ai
      · exact J.di
    · intro i j a
      rcases (by decide : ∀ i : Fin 3,i=0∨i=1∨i=2) j with rfl|rfl|rfl
      · exact sa' i a
      · exact J.da (U' i) a
      · exact J.dd (U' i) a
    · intro i j a
      rcases (by decide : ∀ i : Fin 3,i=0∨i=1∨i=2) j with rfl|rfl|rfl
      · exact T.af i a
      · exact J.af i a
      · exact J.df i a
    · intro i
      rcases (by decide : ∀ i : Fin 3,i=0∨i=1∨i=2) i with rfl|rfl|rfl
      · exact T.probeInd
      · exact J.probeEI
      · exact J.probeFI
    · intro i a b
      rcases (by decide : ∀ i : Fin 3,i=0∨i=1∨i=2) i with rfl|rfl|rfl
      · exact wT a b
      · exact J.probeEW a b
      · exact J.probeFW a b
    · intro i j a
      rcases (by decide : ∀ i : Fin 3,i=0∨i=1∨i=2) i with rfl|rfl|rfl
      · exact conT j a
      · exact J.probeECover (U j) a
      · exact J.probeFCover (U j) a
    · intro i j a
      rcases (by decide : ∀ i : Fin 3,i=0∨i=1∨i=2) i with rfl|rfl|rfl
      · exact rawT j a
      · exact J.probeERaw (U' j) a
      · exact J.probeFRaw (U' j) a
    · intro i j a b
      rcases (by decide : ∀ i : Fin 3,i=0∨i=1∨i=2) i with rfl|rfl|rfl
      · exact tailsT j a b
      · exact J.probeETail (U j) a b
      · exact J.probeFTail (U j) a b
    · intro i a b M E δ ds α hp hm w x tr sep k
      exact kc i ds hp hm tr sep k
    · intro i a
      rcases (by decide : ∀ i : Fin 3,i=0∨i=1∨i=2) i with rfl|rfl|rfl
      · exact nX a
      · exact nA a
      · exact nB a

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
