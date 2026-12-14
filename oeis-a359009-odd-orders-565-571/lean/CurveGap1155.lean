import WholeEdges1155
import FiniteScalarGap1155

namespace Recovery1155
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder A359IVT
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

theorem continuous_open_interval_image1155 (f : R→Point R) (fc : SegmentContinuous f)
    (lo hi : R) : Connected (fun p=>∃ t,lo<t ∧ t<hi ∧ f t=p) := by
  apply connected_of_paths
  intro a b ha hb
  obtain ⟨x,lx,xu,rfl⟩ := ha
  obtain ⟨y,ly,yu,rfl⟩ := hb
  let c := fun t : R=>x+t*(y-x)
  have cn : SeqContinuous c :=
    cont_add (cont_const _) (cont_mul cont_id (cont_const _))
  refine ⟨fun t=>f (c t),⟨fun _ _ h=>fc.1 _ _ (cn _ _ h),fun _ _ h=>fc.2 _ _ (cn _ _ h)⟩,?_,?_,?_⟩
  · have q : c 0=x := by dsimp [c];grind only
    exact congrArg f q
  · have q : c 1=y := by dsimp [c];grind only
    exact congrArg f q
  · intro t tl th
    refine ⟨c t,?_,?_,rfl⟩
    · by_cases zero : t=0
      · subst t;dsimp [c];grind only
      · have T := mul_pos (show 0<t by grind only) (show 0<y-lo by grind only)
        have S := mul_nonneg (show 0≤1-t by grind only) (show 0≤x-lo by grind only)
        dsimp [c]
        grind only
    · by_cases zero : t=0
      · subst t;dsimp [c];grind only
      · have T := mul_pos (show 0<t by grind only) (show 0<hi-y by grind only)
        have S := mul_nonneg (show 0≤1-t by grind only) (show 0≤hi-x by grind only)
        dsimp [c]
        grind only

theorem curve_gap_ends1155 (f : R→Point R) (fc : SegmentContinuous f) (G : PlaneSet)
    (p : Point R) (lo x hi : R) (lx : lo<x) (xh : x<hi) (px : f x=p)
    (within : ∀ t,lo<t→t<hi→G (f t)) :
    BoxClosure (ConnectedComponent G p) (f lo) ∧
      BoxClosure (ConnectedComponent G p) (f hi) := by
  let W : PlaneSet := fun q=>∃ t,lo<t ∧ t<hi ∧ f t=q
  have C := continuous_open_interval_image1155 f fc lo hi
  have sub (q : Point R) (hq : W q) : G q := by
    obtain ⟨t,lt,th,rfl⟩ := hq
    exact within t lt th
  have J (t : R) (lt : lo<t) (th : t<hi) : ConnectedComponent G p (f t) :=
    ⟨W,C,sub,⟨x,lx,xh,px⟩,⟨t,lt,th,rfl⟩⟩
  have close (e : R) (el : e=lo∨e=hi) : BoxClosure (ConnectedComponent G p) (f e) := by
    let v := fun n : Nat => e+approach n*(x-e)
    have c0 := limit_add _ _ _ _ (limit_const e) (limit_mul _ _ _ _ approach_limit (limit_const (x-e)))
    have E : e+0*(x-e)=e := by grind only
    rw [E] at c0
    have P : SeqConvergesPoint (fun n=>f (v n)) (f e) := ⟨fc.1 _ _ c0,fc.2 _ _ c0⟩
    apply (seqClosure_iff_boxClosure _ _).mp
    refine ⟨fun n=>f (v n),?_,P.1,P.2⟩
    intro n
    obtain ⟨tl,th⟩ := approach_bounds n
    rcases el with he|he
    · apply J
      · dsimp [v]; rw [he]
        have m := mul_pos tl (show 0<x-lo by grind only)
        grind only
      · dsimp [v]; rw [he]
        have m := mul_pos (show 0<1-approach n by grind only) (show 0<x-lo by grind only)
        grind only
    · apply J
      · dsimp [v]; rw [he]
        have m := mul_pos (show 0<1-approach n by grind only) (show 0<hi-x by grind only)
        grind only
      · dsimp [v]; rw [he]
        have m := mul_pos tl (show 0<hi-x by grind only)
        grind only
  exact ⟨close lo (Or.inl rfl),close hi (Or.inr rfl)⟩

#print axioms curve_gap_ends1155
end Recovery1155
