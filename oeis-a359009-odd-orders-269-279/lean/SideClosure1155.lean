import LoneFront1155

namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359IVT
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 3500000

theorem near_shorten1155 (p q : Point R) (e : R) (h : Near p q e) :
    ∃ d : R,0<d ∧ ∀ z,Near q z d→Near p z e := by
  unfold Near at h
  obtain ⟨l,lp,l1,l2⟩ := radius_refine (e-(q.x-p.x)) (e-(p.x-q.x)) (by grind only) (by grind only)
  obtain ⟨u,up,u1,u2⟩ := radius_refine (e-(q.y-p.y)) (e-(p.y-q.y)) (by grind only) (by grind only)
  obtain ⟨v,vp,v1,v2⟩ := radius_refine l u lp up
  exact ⟨v,vp,fun z hz=>by unfold Near at *;grind only⟩

theorem radial_circle_both_signs1155 (A : Carrier) (q : Point R) (qa : A.has q)
    (d : R) (dp : 0<d) : (∃ x,Near q x d ∧ A.power x<0) ∧ (∃ y,Near q y d ∧ 0<A.power y) := by
  let b := q.sub A.center
  let go := fun (x : R)=>A.center.add (scale (1+x) b)
  have zero : go 0=q := by
    apply point_ext_rc <;> simp only [go,b,Point.add,Point.sub,scale] <;> grind only
  have cont : SegmentContinuous go := by
    have O := cont_add (cont_const (1:R)) cont_id
    exact ⟨cont_add (cont_const _) (cont_mul O (cont_const _)),cont_add (cont_const _) (cont_mul O (cont_const _))⟩
  have ns := limit_neg approach 0 approach_limit
  have Z : -(0:R)=0 := by grind only
  rw [Z] at ns
  have U : SeqConvergesPoint (fun n=>go (approach n)) q :=
    zero ▸ ⟨cont.1 _ _ approach_limit,cont.2 _ _ approach_limit⟩
  have V : SeqConvergesPoint (fun n=>go (-(approach n))) q :=
    zero ▸ ⟨cont.1 _ _ ns,cont.2 _ _ ns⟩
  obtain ⟨i,I⟩ := near_seq q _ U d dp
  obtain ⟨j,J⟩ := near_seq q _ V d dp
  have eq : b.normSq=A.rsq := by change b.normSq-A.rsq=0 at qa;grind only
  have powF (t : R) : A.power (go t) = (t*(2+t))*A.rsq := by
    have HH : (go t).sub A.center=scale (1+t) b := by
      apply point_ext_rc <;> simp only [go,Point.add,Point.sub,scale] <;> grind only
    unfold Carrier.power circlePower
    rw [HH]
    simp only [scale,Point.normSq] at eq ⊢
    grind only
  refine ⟨⟨go (-(approach j)),J j (by omega),?_⟩,⟨go (approach i),I i (by omega),?_⟩⟩
  · rw [powF]
    have b := approach_bounds j
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by grind only) (by grind only)) A.positive
  · rw [powF]
    have b := approach_bounds i
    exact mul_pos (mul_pos b.1 (by grind only)) A.positive

theorem local_regular_front_open1155 (L : List Carrier) (M : List (Point R))
    (w p : Point R) (reg : regular L M p) (hf : onFrontier (ConnectedComponent (away L) w) p) :
    ∃ d : R,0<d ∧ ∀ q,regular L M q→Near p q d→onFrontier (ConnectedComponent (away L) w) q := by
  let F := ConnectedComponent (away L) w
  obtain ⟨_,A,am,pa,one⟩ := reg
  have O : BoxOpenIn (fun _=>True) F := component_set_open _ (graph_complement_open L) w
  have exception (S : List Carrier) : ∃ e : R,0<e ∧
      ∀ z,Near p z e→∀ B,B∈S→B∈L→B.has z→B=A := by
    induction S with
    | nil => exact ⟨1,by grind only,by simp⟩
    | cons B S ih =>
      obtain ⟨e,ep,E⟩ := ih
      classical
      by_cases eq : B=A ∨ B∉L
      · exact ⟨e,ep,fun z nz C cm cl on=>
          (List.mem_cons.mp cm).elim (fun cb=>cb.symm ▸ eq.elim id (fun k=>False.elim (k (cb ▸ cl))))
            (fun cS=>E z nz C cS cl on)⟩
      · have bn : B∈L := Classical.byContradiction (fun n=>eq (Or.inr n))
        have bp : ¬B.has p := fun h=>eq (Or.inl (one B bn h))
        obtain ⟨u,up,U⟩ := circle_complement_open B p trivial bp
        obtain ⟨v,vp,ve,vu⟩ := radius_refine e u ep up
        refine ⟨v,vp,fun z hz C cm cl on=>?_⟩
        rcases List.mem_cons.mp cm with cb|cs
        · exact False.elim (U z trivial (by unfold Near at *;grind only) (cb ▸ on))
        · exact E z (by unfold Near at *;grind only) C cs cl on
  obtain ⟨e,ep,E⟩ := exception L
  obtain ⟨S,T,d,dp,sc,tc,slow,thigh,sl,th⟩ := circle_local_connected_patches1155 A p pa e ep
  obtain ⟨z,zF,znear⟩ := hf.1 d dp
  have nz : A.power z≠0 := fun zero => in_component_in_set zF ⟨A,am,zero⟩
  have drawn_pure (q : Point R) (nq : Near p q e) (f : onFrontier F q) : A.has q := by
    have t := component_frontier_not_in_open_set _ (graph_complement_open L) w q f
    obtain ⟨B,bm,bq⟩ : drawn L q := Classical.byContradiction (fun qn=>t qn)
    have eq := E q nq B bm bm bq
    exact eq ▸ bq
  have mS (q : Point R) (h : S q) (f : onFrontier F q) : False := by
    have K := slow q h
    have z := drawn_pure q K.1 f
    change A.power q=0 at z
    grind only
  have mT (q : Point R) (h : T q) (f : onFrontier F q) : False := by
    have K := thigh q h
    have z := drawn_pure q K.1 f
    change A.power q=0 at z
    grind only
  obtain ⟨b,bp,be,bd⟩ := radius_refine e d ep dp
  refine ⟨b,bp,fun q qr qnear=>⟨?_,?_⟩⟩
  · have nad : Near p q d := by unfold Near at *;grind only
    have nae : Near p q e := by unfold Near at *;grind only
    obtain ⟨_,C,cm,cq,_⟩ := qr
    have aq : A.has q := (E q nae C cm cm cq) ▸ cq
    obtain ⟨s,sp,U⟩ := near_shorten1155 p q d nad
    intro t tp
    obtain ⟨u,up,us,ut⟩ := radius_refine s t sp tp
    obtain ⟨⟨x,xn,xneg⟩,⟨y,yn,ypos⟩⟩ := radial_circle_both_signs1155 A q aq u up
    by_cases k : A.power z<0
    · have xf := contained_component_of_frontier_disjoint F S O (fun r rcl rn rs=>mS r rs ⟨rcl,rn⟩) z x zF
        ⟨S,sc,(fun _ h=>h),sl z znear k,sl x (U x (by unfold Near at *;grind only)) xneg⟩
      exact ⟨x,xf,by unfold Near at *;grind only⟩
    · have m : 0<A.power z := by grind only
      have yf := contained_component_of_frontier_disjoint F T O (fun r rcl rn rs=>mT r rs ⟨rcl,rn⟩) z y zF
        ⟨T,tc,(fun _ h=>h),th z znear m,th y (U y (by unfold Near at *;grind only)) ypos⟩
      exact ⟨y,yf,by unfold Near at *;grind only⟩
  · intro qF
    obtain ⟨_,C,cm,cq,_⟩ := qr
    exact in_component_in_set qF ⟨C,cm,cq⟩

#print axioms local_regular_front_open1155
end A359AllOrder
