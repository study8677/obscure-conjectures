import RankLifts

namespace PoweredCatalan.CallanGrowth

def PermWord (p : List Nat) : Prop := p.Perm ((List.range p.length).map Nat.succ)

theorem permWord_nodup {p : List Nat} (h : PermWord p) : p.Nodup := by
  have hm : ((List.range p.length).map Nat.succ).Nodup := by
    apply List.pairwise_map.mpr
    exact List.nodup_range.imp (fun he hh => he (Nat.succ.inj hh))
  exact h.nodup_iff.mpr hm

theorem permWord_bounds {p : List Nat} (h : PermWord p) (x : Nat) (hx : x∈p) :
    0<x ∧ x≤p.length := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (h.mem_iff.mp hx)
  have h2 := List.mem_range.mp hj
  omega

theorem permWord_one {p : List Nat} (h : PermWord p) (hp : 0<p.length) : 1∈p :=
  h.mem_iff.mpr (List.mem_map.mpr ⟨0,List.mem_range.mpr hp,rfl⟩)

theorem permWord_standard (w : List Nat) (h : w.Nodup) : PermWord (standard w) := by
  unfold PermWord
  rw [standard_ranks,List.length_map,←standard_ranks]
  exact standard_normalized w h

theorem split_bounds (L R : List Nat) (h : PermWord (L++1::R)) :
    ∀ x∈L++R, 1<x ∧ x≤(L++1::R).length := by
  have nd := permWord_nodup h
  rw [List.nodup_append] at nd
  have noR : 1∉R := (List.nodup_cons.mp nd.2.1).1
  have noL : 1∉L := by
    intro he
    exact nd.2.2 1 he 1 (by simp) rfl
  intro x hx
  have he : x∈L++1::R := by
    rcases List.mem_append.mp hx with hx|hx <;> simp [hx]
  have hb := permWord_bounds h x he
  have hn : x≠1 := by
    intro he; subst x
    rcases List.mem_append.mp hx with he|he
    · exact noL he
    · exact noR he
  omega

theorem split_nodup (L R : List Nat) (h : PermWord (L++1::R)) :
    L.Nodup ∧ R.Nodup := by
  have nd := permWord_nodup h
  rw [List.nodup_append] at nd
  exact ⟨nd.1,(List.nodup_cons.mp nd.2.1).2⟩

theorem reconstructed_labels (L R : List Nat) (n : Nat)
    (hn : (L++1::R).length=n) (h : PermWord (L++1::R)) :
    ((R.map (fun x=>x-1)) ++ ((L.map (fun x=>x-1)) ++ [n])).Perm
      ((List.range n).map Nat.succ) := by
  have hp : 0<n := by rw [← hn]; simp; omega
  have he := h.map (fun x=>x-1)
  unfold PermWord at h
  have hr : (((List.range (L++1::R).length).map Nat.succ).map (fun x=>x-1)) =
      List.range n := by
    rw [hn,List.map_map]
    have hh : (fun x => x-1) ∘ Nat.succ = id := by funext x; rfl
    rw [hh,List.map_id]
  rw [hr,List.map_append,List.map_cons] at he
  change ((L.map (fun x=>x-1)) ++ 0::R.map (fun x=>x-1)).Perm (List.range n) at he
  have move := List.perm_append_comm (l₁ := [0]) (l₂ := L.map (fun x=>x-1))
  have hp0 := move.append_right (R.map (fun x=>x-1))
  have hp1 : (0 :: ((L.map (fun x=>x-1)) ++ R.map (fun x=>x-1))).Perm (List.range n) := by
    exact (by simpa [List.append_assoc] using hp0 : (_ : List Nat).Perm _).trans he
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  rw [List.range_succ_eq_map] at hp1
  have hsum := (List.perm_append_comm.trans hp1.cons_inv).append_right [j+1]
  rw [List.range_succ,List.map_append]
  simpa [List.append_assoc] using hsum

end PoweredCatalan.CallanGrowth
