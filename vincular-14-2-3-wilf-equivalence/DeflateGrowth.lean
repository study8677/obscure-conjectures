import SuffixConservation

namespace VincularFrontier

def deflateEnd : List Nat → List Nat
  | [] => []
  | [a] => List.replicate (a-1) 1
  | a::b::s => a::deflateEnd (b::s)

theorem deflate_append_last (u : List Nat) (c : Nat) :
    deflateEnd (u++[c])=u++List.replicate (c-1) 1 := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    cases u with
    | nil => rfl
    | cons b u =>
      change a::deflateEnd ((b::u)++[c])=a::((b::u)++List.replicate (c-1) 1)
      rw [ih]

theorem deflate_cons_nonempty (a : Nat) (t : List Nat) (h : t≠[]) :
    deflateEnd (a::t)=a::deflateEnd t := by
  cases t with
  | nil => contradiction
  | cons b t => rfl

theorem childrenAux_ones (a n : Nat) :
    compositionChildrenAux a (List.replicate n 1) =
      (List.range (n+1)).map (fun d=>(a+d)::List.replicate (n-d) 1) := by
  induction n generalizing a with
  | zero => simp [compositionChildrenAux,show List.range 1=[0] from rfl]
  | succ n ih =>
    rw [List.replicate_succ, compositionChildrenAux,ih (a+1),
      show List.range 1=[0] from rfl,
      show List.range (n+1+1)=0::(List.range (n+1)).map Nat.succ from List.range_succ_eq_map (n:=n+1)]
    simp only [List.map_cons,List.map_nil,Nat.add_zero,Nat.sub_zero,List.singleton_append,
      List.map_map]
    congr 1
    apply List.map_congr_left
    intro d _
    simp [show a+1+d=a+(d+1) by omega,show n+1-(d+1)=n-d by omega]

theorem deflate_childrenAux (a : Nat) (t : List Nat) (v : PositiveBlocks t) (h : t≠[]) :
    (compositionChildrenAux a t).map deflateEnd =
      compositionChildrenAux a (deflateEnd t) ++ [List.replicate (a+t.length-1) 1] := by
  induction t generalizing a with
  | nil => contradiction
  | cons c t ih =>
    cases t with
    | nil =>
      have hc : 0<c := v c List.mem_cons_self
      change (compositionChildrenAux a [c]).map deflateEnd=_
      rw [compositionChildrenAux,List.map_append,List.map_map]
      simp only [compositionChildrenAux,deflateEnd,List.length_cons,List.length_nil,List.map_cons,List.map_nil]
      rw [childrenAux_ones,show c-1+1=c by omega]
      congr 1
      · apply List.map_congr_left
        intro d hd
        have z := List.mem_range.mp hd
        simp [deflateEnd,show c-d-1=c-1-d by omega]
    | cons x t =>
      have e : x::t≠[] := by simp
      have vt : PositiveBlocks (x::t) := fun k hk=>v k (List.mem_cons_of_mem _ hk)
      rw [compositionChildrenAux,List.map_append,List.map_map,ih (a+1) vt e,
        deflate_cons_nonempty _ _ e,compositionChildrenAux,←List.append_assoc]
      congr 1
      simp [Nat.add_comm 1,Nat.add_assoc]

theorem deflate_children (t : List Nat) (v : PositiveBlocks t) (h : t≠[]) :
    (compositionChildren t).map deflateEnd =
      compositionChildren (deflateEnd t) ++ [List.replicate t.length 1] := by
  rw [compositionChildren,compositionChildren,deflate_childrenAux _ _ v h]
  simp [show 1+t.length-1=t.length by omega]


theorem child_nonempty (b t : List Nat) (h : t∈compositionChildren b) : t≠[] := by
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp (show t∈(retainedCutsAux 0 b).map (fun p=>(p.1+1)::p.2) by
    rwa [←shiftedChildren 0 b])
  simp

theorem iterate_valid (L : List (List Nat)) (n : Nat)
    (H : ∀ b∈L, PositiveBlocks b ∧ b≠[]) (c : List Nat) (hc : c∈iteratePool L n) :
    PositiveBlocks c ∧ c≠[] := by
  induction n generalizing c with
  | zero => exact H c hc
  | succ n ih =>
    rw [iteratePool_right,growPool,List.mem_flatMap] at hc
    obtain ⟨b,hb,hh⟩ := hc
    exact ⟨(child_pos_and_mass b c (ih b hb).1 hh).1,child_nonempty b c hh⟩

theorem flatMap_pointwise_append_perm {α β : Type} (L : List α) (f g : α→List β) :
    (L.flatMap (fun x=>f x++g x)).Perm ((L.flatMap f)++(L.flatMap g)) := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons]
    refine (ih.append_left (f a++g a)).trans ?_
    repeat rw [List.append_assoc]
    apply List.Perm.append_left
    rw [←List.append_assoc,←List.append_assoc (t.flatMap f)]
    exact List.Perm.append_right _ List.perm_append_comm

theorem deflate_pool_step (L : List (List Nat)) (v : ∀ b∈L, PositiveBlocks b ∧ b≠[]) :
    ((growPool L).map deflateEnd).Perm
      (growPool (L.map deflateEnd) ++ seedPool (L.map (fun b=>(b.length,0)))) := by
  unfold growPool
  rw [List.map_flatMap,List.flatMap_map]
  have e : (L.flatMap (fun b=>(compositionChildren b).map deflateEnd)) =
      L.flatMap (fun b=>compositionChildren (deflateEnd b)++[List.replicate b.length 1]) := by
    apply flatMap_congr_on
    intro b hb
    exact deflate_children b (v b hb).1 (v b hb).2
  rw [e]
  simpa only [seedPool,List.flatMap_map,Function.comp_apply,seedDesc] using
    flatMap_pointwise_append_perm L (fun b=>compositionChildren (deflateEnd b)) (fun b=>[List.replicate b.length 1])

theorem deflate_iterate_is_seedPool (b : List Nat) (vb : PositiveBlocks b) (hb : b≠[])
    (k : Nat) (hk : deflateEnd b=List.replicate k 1) (n : Nat) :
    ∃ ks : List (Nat×Nat), ((iteratePool [b] n).map deflateEnd).Perm (seedPool ks) ∧
      ∀ x∈ks, x.2≤n := by
  induction n with
  | zero =>
    refine ⟨[(k,0)],?_,?_⟩
    · simp [iteratePool,seedPool,seedDesc,hk]
    · intro x h
      simp only [List.mem_singleton] at h
      simp [h]
  | succ n ih =>
    obtain ⟨ks,hp,ht⟩ := ih
    let L := iteratePool [b] n
    have v : ∀ c∈L, PositiveBlocks c ∧ c≠[] := by
      intro c hc
      apply iterate_valid [b] n _ c hc
      intro t h
      simp only [List.mem_singleton] at h
      subst t
      exact ⟨vb,hb⟩
    refine ⟨ks.map (fun p=>(p.1,p.2+1))++L.map (fun t=>(t.length,0)),?_,?_⟩
    · rw [iteratePool_right]
      have e := deflate_pool_step L v
      refine e.trans ?_
      unfold seedPool
      rw [List.flatMap_append]
      apply List.Perm.append_right
      change (growPool (L.map deflateEnd)).Perm (seedPool (ks.map (fun p=>(p.1,p.2+1))))
      rw [←seedPool_step]
      exact hp.flatMap_right _
    · intro x h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
        exact Nat.succ_le_succ (ht y hy)
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
        exact Nat.zero_le _


theorem cut_pool_symm_of_seedPool (ks : List (Nat×Nat)) (n : Nat)
    (hs : ∀ p∈ks, p.2≤n)
    (H : ∀ k d, d≤n →
        (wholeCuts (seedDesc k d)).Perm ((wholeCuts (seedDesc k d)).map Prod.swap)) :
    (wholeCuts (seedPool ks)).Perm ((wholeCuts (seedPool ks)).map Prod.swap) := by
  induction ks with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨k,d⟩
    have h := ih (fun p hp=>hs p (List.mem_cons_of_mem _ hp))
    change (wholeCuts (seedDesc k d++seedPool t)).Perm ((wholeCuts (seedDesc k d++seedPool t)).map Prod.swap)
    unfold wholeCuts at h ⊢
    rw [List.flatMap_append,List.map_append]
    exact (H k d (hs _ List.mem_cons_self)).append h

theorem cut_pool_symm_deflated (b : List Nat) (vb : PositiveBlocks b) (hb : b≠[])
    (k : Nat) (hk : deflateEnd b=List.replicate k 1) (n : Nat)
    (H : ∀ k d, d≤n →
        (wholeCuts (seedDesc k d)).Perm ((wholeCuts (seedDesc k d)).map Prod.swap)) :
    let L := wholeCuts ((iteratePool [b] n).map deflateEnd)
    L.Perm (L.map Prod.swap) := by
  obtain ⟨ks,hp,ht⟩ := deflate_iterate_is_seedPool b vb hb k hk n
  let u := hp.flatMap_right rowCuts
  exact u.trans ((cut_pool_symm_of_seedPool ks n ht H).trans (u.map Prod.swap).symm)

end VincularFrontier
