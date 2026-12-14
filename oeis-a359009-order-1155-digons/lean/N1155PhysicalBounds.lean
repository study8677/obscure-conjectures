import N1155CrescentData
import EuclideanFrame

namespace N1155
open IntCap AwgnCompletion A359AllOrder A359Topology Lean.Grind Lean.Grind.OrderedRing
open N235 (sm sm_add sm_sub upper_scaled cancel_pos_left)
attribute [local instance] Ring.intCast
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

noncomputable def chartBack (a v : Point R) : Point R :=
  (centerA a).add (unorient (frame a) v)

theorem frame_covers (a : Point R)
    (hs : Covers seedBox (a.scalePow (seedScale:R))) :
    Covers capA (sm (seedScale:R) (centerA a)) ∧
    Covers capW (sm (seedScale:R) (frame a)) := by
  let H := rootHighFromSeed a hs
  have aH := V.add_sound (H 0 (by decide)) (H 22 (by decide))
  have bH := V.add_sound (H 214 (by decide)) (H 1153 (by decide))
  change Covers capA ((sm (seedScale:R) (a.cpow 0)).add (sm (seedScale:R) (a.cpow 22))) at aH
  change Covers capB ((sm (seedScale:R) (a.cpow 214)).add (sm (seedScale:R) (a.cpow 1153))) at bH
  rw [sm_add] at aH bH
  have d := V.sub_sound bH aH
  rw [sm_sub] at d
  exact ⟨aH,d⟩

theorem cap_geometry (a v : Point R) (hd : 0<(frame a).normSq)
    (h : (data a).insideClosed v) :
    let p := unorient (frame a) v
    p.normSq ≤ ((a.cpow 0).sub (a.cpow 22)).normSq ∧
    ((a.cpow 214).sub (a.cpow 1153)).normSq ≤ (p.sub (frame a)).normSq := by
  let w := frame a
  let p := unorient w v
  have eq : orient w p=v := orient_unorient w v (by grind)
  have m : (data a).insideClosed (orient w p) := by rwa [eq]
  exact (orient_closed_iff w p _ _ hd).mp m

theorem projection_covers (a v : Point R)
    (hs : Covers seedBox (a.scalePow (seedScale:R)))
    (hc : (data a).insideClosed v) : Covers projected (v.scalePow (seedScale:R)) := by
  let w := frame a
  let p := unorient w v
  let d := w.normSq
  let r := ((a.cpow 0).sub (a.cpow 22)).normSq
  let T := ((a.cpow 214).sub (a.cpow 1153)).normSq
  let H : R := (seedScale:R)
  let S : R := (scaleH2:R)
  obtain ⟨dd,rr,tt⟩ := high_measures a.cpow (fun k hk => rootHighFromSeed a hs k (by omega))
  change Contains capD (S*d) at dd
  change Contains capRSmall (S*r) at rr
  change Contains capRLarge (S*T) at tt
  have hd : 0<d := (data_admissible a hs).dpos
  have hS : S=H*H := by simp only [S,H,scaleH2,Ring.intCast_mul]
  have len := I.mul_sound dd rr
  have len' : Contains capM2 (((scaleH2*scaleH2 : Int):R)*(d*r)) := by
    rw [Ring.intCast_mul]
    change Contains capM2 (S*S*(d*r))
    have e : S*S*(d*r)=S*d*(S*r) := by grind only
    rw [e]
    exact len
  have m := upper_scaled (by decide : 0<scaleH2*scaleH2) (by decide : 0≤scaleH2) chartMb len'
  simp only [Ring.intCast_mul] at m
  have e := I.sub_sound (I.add_sound dd rr) tt
  have ee : Contains capE (S*(d+r-T)) := by
    have eq : S*(d+r-T)=(S*d+S*r)-S*T := by grind
    rwa [eq]
  have u := upper_scaled (by decide : 0<scaleH2) (by decide : 0≤seedScale) chartUb ee
  have n := castLE (F:=R) _ _ chartY
  simp only [Ring.intCast_sub,Ring.intCast_mul] at n
  simp only [Ring.intCast_mul] at u
  have pH := cap_geometry a v hd hc
  have hb : 0<H := pos_intCast_of_pos _ (by decide)
  have hm : 0≤(mU:R) := nonneg_intCast_of_nonneg _ (by decide)
  have hu : (projU:R)≤0 := nonpos_intCast_of_nonpos _ (by decide)
  have hn : 0≤(yU:R) := nonneg_intCast_of_nonneg _ (by decide)
  have hm' : (H*H)*(w.normSq*r)≤(mU:R)*(mU:R) := by
    change (H*H)*(d*r)≤_
    rw [← hS]
    exact m
  have d' : 0≤w.normSq := by change 0≤d;grind
  have uu : H*(w.normSq+r-T) ≤ 2*(projU:R) := u
  obtain ⟨xl,xh,yl,yh⟩ := scaled_projection_crescent p w r T H
    (mU:R) (projU:R) (yU:R) hb d' hm hu hn pH.1 pH.2 hm' uu n
  have eq : orient w p=v := orient_unorient w v (by change w.normSq≠0;change d≠0;grind)
  rw [← eq]
  change ((↑(-mU):R)≤H*(w.dot p) ∧ H*(w.dot p)≤(projU:R)) ∧
    ( (↑(-yU):R)≤H*(w.cross p) ∧ H*(w.cross p)≤(yU:R) )
  simpa only [Ring.intCast_neg] using And.intro (And.intro xl xh) (And.intro yl yh)

theorem scaled_division_interval {n o : I} {q z : R}
    (hn : Contains n ((scaleH2:R)*q))
    (hz : Contains capD ((scaleH2:R)*z)) (hd : 0<z)
    (h : divisionBounds n o) : Contains o ((seedScale:R)*(q/z)) := by
  let H : R := (seedScale:R)
  let S : R := (scaleH2:R)
  let l : R := (o.lo:R)
  let u : R := (o.hi:R)
  change l≤H*(q/z) ∧ H*(q/z)≤u
  obtain ⟨⟨nl,nu⟩,⟨dl,du⟩⟩ := And.intro hn hz
  change (n.lo:R)≤S*q at nl
  change S*q≤(n.hi:R) at nu
  change (capD.lo:R)≤S*z at dl
  change S*z≤(capD.hi:R) at du
  obtain ⟨c₁,c₂,c₃,c₄⟩ := h
  have d₁ := castLE (F:=R) _ _ c₁
  have d₂ := castLE (F:=R) _ _ c₂
  have d₃ := castLE (F:=R) _ _ c₃
  have d₄ := castLE (F:=R) _ _ c₄
  simp only [Ring.intCast_mul] at d₁ d₂ d₃ d₄
  have hH : 0≤H := nonneg_intCast_of_nonneg _ (by decide)
  have hS : 0<S := pos_intCast_of_pos _ (by decide)
  have ql := mul_le_mul_of_nonneg_left nl hH
  have qu := mul_le_mul_of_nonneg_left nu hH
  have tlo : l*(S*z)≤H*(S*q) := by
    by_cases hh : 0≤l
    · have g := mul_le_mul_of_nonneg_left du hh
      grind
    · have g := mul_le_mul_of_nonneg_left dl (show 0≤ -l by grind)
      grind
  have thi : H*(S*q)≤u*(S*z) := by
    by_cases hh : 0≤u
    · have g := mul_le_mul_of_nonneg_left dl hh
      grind
    · have g := mul_le_mul_of_nonneg_left du (show 0≤ -u by grind)
      grind
  have eql : z*(q/z)=q := by
    have h := Field.div_mul_cancel (x:=q) (show z≠0 by grind)
    grind
  have pos : 0<S*z := mul_pos hS hd
  constructor
  · apply cancel_pos_left pos
    grind
  · apply cancel_pos_left pos
    grind

theorem physical_covers (a v : Point R)
    (hs : Covers seedBox (a.scalePow (seedScale:R)))
    (hc : (data a).insideClosed v) :
    Covers physicalCap1155 ((chartBack a v).scalePow (blockScale1155:R)) := by
  let w := frame a
  let X := w.x*v.x-w.y*v.y
  let Y := w.y*v.x+w.x*v.y
  let d := w.normSq
  let H : R := (seedScale:R)
  let S : R := (scaleH2:R)
  have hd : 0<d := (data_admissible a hs).dpos
  obtain ⟨aB,wB⟩ := frame_covers a hs
  change Covers capW (w.scalePow H) at wB
  have vn := V.cmul_sound wB (projection_covers a v hs hc)
  rw [Point.scalePow_cmul] at vn
  have hS : S=H*H := by simp only [S,H,scaleH2,Ring.intCast_mul]
  rw [← hS] at vn
  have hx : Contains chartNum.x (S*X) := vn.1
  have hy : Contains chartNum.y (S*Y) := by
    have he : (w.cmul v).y=Y := by dsimp [Point.cmul,Y];grind
    have m := vn.2
    change Contains chartNum.y (S*(w.cmul v).y) at m
    rwa [he] at m
  have dB : Contains capD (S*d) := (high_measures a.cpow
    (fun k hk => rootHighFromSeed a hs k (by omega))).1
  have hC : Covers offset (sm H (unorient w v)) :=
    ⟨scaled_division_interval hx dB hd divisionX,
     scaled_division_interval hy dB hd divisionY⟩
  have g := V.add_sound aB hC
  rw [sm_add] at g
  change Covers precisePhysical ((chartBack a v).scalePow H) at g
  obtain ⟨Bx,By⟩ := Bool.and_eq_true_iff.mp physicalRefinement
  obtain ⟨Lx,Ux⟩ := _root_.of_decide_eq_true Bx
  obtain ⟨Ly,Uy⟩ := _root_.of_decide_eq_true By
  exact ⟨N235.rescaleBox (by decide) (by decide) Lx Ux g.1,
    N235.rescaleBox (by decide) (by decide) Ly Uy g.2⟩

#print axioms projection_covers
#print axioms physical_covers
end N1155
