import N1155LiteralConnected

namespace N1155
open N235 (sm sm_norm cpow_norm)
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000
open Lean.Grind Std IntCap AwgnCompletion A359Topology
open Lean.Grind.OrderedRing
attribute [local instance] Ring.intCast
local notation "R" => RatCompletion

theorem no_marked_in_cap (a p : Point R) (hu : a.normSq=1)
    (outer : 4<(chartBack a p).normSq) : ¬OnRegularVertex a p := by
  rintro ⟨k,_,rflEq⟩
  rw [rflEq,sm_norm,cpow_norm,hu,Semiring.one_pow] at outer
  grind only

theorem no_alias_small (a : Point R) (hc : Admissible (data a))
    (clear : ∀ v,(data a).insideClosed v→¬OtherOnChart a v)
    (i j : Nat) (hij : IsLabel i j)
    (e : chartPower a i j = chartPower a 0 22) : (i,j)=(0,22) := by
  let c := data a
  let p : Point R := ⟨c.left 0,0⟩
  have pA : c.smallArc p := ⟨by have := hc.hpos;grind,rfl⟩
  have sig := small_boundary_signs c hc p pA
  have closed := (smallArc_frontier c hc p pA).2
  obtain ⟨l,r⟩ := chart_zero_iff a p hc.dpos
  have ex : chartPower a i j p=0 := by rw [e];exact l.mpr sig.1
  by_cases h : (i,j)=(0,22)
  · exact h
  · by_cases hh : (i,j)=(214,1153)
    · cases hh
      exact False.elim ((Preorder.ne_of_gt sig.2) (r.mp ex))
    · exact False.elim (clear p closed ⟨i,j,hij.1,hij.2,h,hh,ex⟩)

theorem no_alias_large (a : Point R) (hc : Admissible (data a))
    (clear : ∀ v,(data a).insideClosed v→¬OtherOnChart a v)
    (i j : Nat) (hij : IsLabel i j)
    (e : chartPower a i j = chartPower a 214 1153) : (i,j)=(214,1153) := by
  let c := data a
  let p : Point R := ⟨c.right 0,0⟩
  have pA : c.largeArc p := ⟨by have := hc.hpos;grind,rfl⟩
  have sig := large_boundary_signs c hc p pA
  have closed := (largeArc_frontier c hc p pA).2
  obtain ⟨l,r⟩ := chart_zero_iff a p hc.dpos
  have ex : chartPower a i j p=0 := by rw [e];exact r.mpr sig.1
  by_cases h : (i,j)=(214,1153)
  · exact h
  · by_cases hh : (i,j)=(0,22)
    · cases hh
      exact False.elim ((Preorder.ne_of_lt sig.2) (l.mp ex))
    · exact False.elim (clear p closed ⟨i,j,hij.1,hij.2,hh,h,ex⟩)

theorem graphRegular_sub_broad (a p : Point R) (hc : Admissible (data a))
    (clear : ∀ v,(data a).insideClosed v→¬OtherOnChart a v)
    (h : GraphRegular a p) : (data a).broadRegular (foreignProd a) p := by
  obtain ⟨l,r⟩ := chart_zero_iff a p hc.dpos
  obtain ⟨_,i,j,ij,h0,H⟩ := h
  by_cases hs : (data a).powerSmall p=0
  · have eq := H 0 22 (by unfold IsLabel;decide) (l.mpr hs)
    have alias (k m : Nat) (kl : IsLabel k m) (q : chartPower a k m p=0) :
        (k,m)=(0,22) := no_alias_small a hc clear k m kl ((H k m kl q).trans eq.symm)
    refine Or.inl ⟨hs,?_,?_⟩
    · intro b
      have e := alias 214 1153 (by unfold IsLabel;decide) (r.mpr b)
      cases e
    · intro b
      obtain ⟨k,l,hk,hl,hA,_,zero⟩ := (foreignProd_zero_iff a p).mp b
      exact hA (alias k l ⟨hk,hl⟩ zero)
  · by_cases hb : (data a).powerLarge p=0
    · have eq := H 214 1153 (by unfold IsLabel;decide) (r.mpr hb)
      have alias (k m : Nat) (kl : IsLabel k m) (q : chartPower a k m p=0) :
          (k,m)=(214,1153) := no_alias_large a hc clear k m kl ((H k m kl q).trans eq.symm)
      refine Or.inr (Or.inl ⟨hs,hb,?_⟩)
      intro b
      obtain ⟨k,l,hk,hl,_,hB,zero⟩ := (foreignProd_zero_iff a p).mp b
      exact hB (alias k l ⟨hk,hl⟩ zero)
    · have d1 : (i,j)≠(0,22) := fun e=>by cases e;exact hs (l.mp h0)
      have d2 : (i,j)≠(214,1153) := fun e=>by cases e;exact hb (r.mp h0)
      exact Or.inr (Or.inr ⟨hs,hb,(foreignProd_zero_iff a p).mpr ⟨i,j,ij.1,ij.2,d1,d2,h0⟩⟩)

theorem small_is_graphRegular (a p : Point R) (hc : Admissible (data a))
    (hu : a.normSq=1) (outer : ∀ v,(data a).insideClosed v→4<(chartBack a v).normSq)
    (clear : ∀ v,(data a).insideClosed v→¬OtherOnChart a v)
    (hp : (data a).smallArc p) : GraphRegular a p := by
  have closed := (smallArc_frontier (data a) hc p hp).2
  have h := small_boundary_signs (data a) hc p hp
  obtain ⟨l,r⟩ := chart_zero_iff a p hc.dpos
  refine ⟨no_marked_in_cap a p hu (outer p closed),0,22,by unfold IsLabel;decide,l.mpr h.1,?_⟩
  intro k m kl pz
  by_cases ha : (k,m)=(0,22)
  · cases ha;rfl
  · by_cases hb : (k,m)=(214,1153)
    · cases hb;exact False.elim ((Preorder.ne_of_gt h.2) (r.mp pz))
    · exact False.elim (clear p closed ⟨k,m,kl.1,kl.2,ha,hb,pz⟩)

theorem large_is_graphRegular (a p : Point R) (hc : Admissible (data a))
    (hu : a.normSq=1) (outer : ∀ v,(data a).insideClosed v→4<(chartBack a v).normSq)
    (clear : ∀ v,(data a).insideClosed v→¬OtherOnChart a v)
    (hp : (data a).largeArc p) : GraphRegular a p := by
  have closed := (largeArc_frontier (data a) hc p hp).2
  have h := large_boundary_signs (data a) hc p hp
  obtain ⟨l,r⟩ := chart_zero_iff a p hc.dpos
  refine ⟨no_marked_in_cap a p hu (outer p closed),214,1153,by unfold IsLabel;decide,r.mpr h.1,?_⟩
  intro k m kl pz
  by_cases ha : (k,m)=(214,1153)
  · cases ha;rfl
  · by_cases hb : (k,m)=(0,22)
    · cases hb;exact False.elim ((Preorder.ne_of_lt h.2) (l.mp pz))
    · exact False.elim (clear p closed ⟨k,m,kl.1,kl.2,hb,ha,pz⟩)

end N1155
