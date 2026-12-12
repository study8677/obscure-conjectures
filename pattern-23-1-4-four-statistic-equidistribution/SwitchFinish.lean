import SwitchReplay

namespace PoweredCatalan.SwitchWords

abbrev Output := Nat × List Nat

def output (s : State) : Output := (s.points,s.marks)

def outputRoot (s : State) : Output :=
  (s.points, if s.degree=1 then 1::s.marks else s.marks)

def restOrd (s : State) : States :=
  ((List.range (s.degree-2)).flatMap fun j =>
    (List.range (j+2)).map fun a=>wrap none s (j+2) a) ++
  ((List.range (s.degree-1)).map fun a=>wrap none s s.degree a)

theorem ordinary_cons_one (s : State) (h : 2≤s.degree) :
    ordinary s=wrap none s 1 0 :: restOrd s := by
  have e : s.degree-1=s.degree-2+1 := by omega
  have r : List.range (s.degree-1)=0::(List.range (s.degree-2)).map Nat.succ := by
    rw [e,List.range_succ_eq_map]
  have w := congrArg (List.flatMap (fun j => (List.range (j+1)).map (fun a=>wrap none s (j+1) a))) r
  unfold ordinary restOrd
  rw [w,List.flatMap_cons,List.flatMap_map]
  rfl

theorem restOrd_not_one (s x : State) (h : 2≤s.degree) (hx : x∈restOrd s) :
    x.degree≠1 := by
  unfold restOrd at hx
  rcases List.mem_append.mp hx with hh|hh
  · obtain ⟨b,hb,he⟩ := List.mem_flatMap.mp hh
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    simp [wrap]
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hh
    simp [wrap]
    omega

theorem final_single (s : State) :
    ((interior none s).map outputRoot).Perm ((interior (some 1) s).map output) := by
  cases hs : s.degree with
  | zero => simp [interior,hs]
  | succ k =>
    cases k with
    | zero =>
      simp [interior,hs,wrap,output,outputRoot]
    | succ k =>
      have h2 : 2≤s.degree := by omega
      rw [interior_split,interior_split,ordinary_cons_one s h2]
      have hn : s.degree≠0 := by omega
      have no : s.degree≠1 := by omega
      simp only [diagonal,hn,ite_false,List.cons_append,List.map_cons,List.map_append,List.map_nil]
      have he : (restOrd s).map outputRoot=(restOrd s).map output := by
        apply List.map_congr_left
        intro t ht
        simp [outputRoot,output,restOrd_not_one s t h2 ht]
      rw [he]
      have inc : 1<s.degree := by omega
      simp [outputRoot,output,bump,wrap,no,inc]
      have move₁ := List.perm_append_comm
        (l₁ := [(s.points+1,1::s.marks)])
        (l₂ := (restOrd s).map output++[(s.points+1,s.marks)])
      have move₂ := (List.perm_append_comm
        (l₁ := (restOrd s).map output) (l₂ := [(s.points+1,s.marks)]))
          |>.append_right [(s.points+1,1::s.marks)]
      apply move₁.trans
      simp_all [List.append_assoc]

def finishSource (y : States) : List Output := y.map outputRoot
def finishTarget (x : States) : List Output := (sweep (some 1) x).map output

theorem finish_agree (x y : States) (hy : y.Perm (sweep none x)) :
    (finishSource y).Perm (finishTarget x) := by
  unfold finishSource
  apply (hy.map outputRoot).trans
  unfold finishTarget sweep
  rw [List.map_flatMap,List.map_flatMap]
  exact PoweredCatalan.FiberProduct.flatmap_congr _ _ x (fun a _=>final_single a)

theorem switch_replay (word : List Event) :
    (finishSource (replay word [base] []).2).Perm
      (finishTarget (replay word [base] []).1) :=
  finish_agree _ _ (replay_initial word)

end PoweredCatalan.SwitchWords
