-- Remapping alike slots
-- =====================
-- Two lists of slots alike with gap 1 and period 1 have the same coordinates
-- up to a renaming of copy numbers. In each segment the renaming sends every
-- entry of the first list to the entry of the second at the same index. It
-- keeps order, adjacency, being zero, being below the number of copies and
-- being the last copy.
import Plan
import Stream

namespace Words.Unfold

variable {k : Nat}

-- The partner in vs of the first occurrence of x in us; x itself if none.
def swap : List Int → List Int → Int → Int
  | u :: us, v :: vs, x => if u = x then v else swap us vs x
  | _, _, x => x

theorem swap_get : ∀ {us vs : List Int} {i : Nat} {a c : Int},
    (∀ (i j : Nat) a c d, us[i]? = some a → us[j]? = some a →
      vs[i]? = some c → vs[j]? = some d → c = d) →
    us[i]? = some a → vs[i]? = some c → swap us vs a = c
  | [], _, _, _, _, _, p, _ => nomatch p
  | _ :: _, [], _, _, _, _, _, q => nomatch q
  | u :: us, v :: vs, i, a, c, same, p, q => by
    rw [swap]
    by_cases ua : u = a
    · rw [ite_eq_left ua]; exact same 0 i a v c (congrArg some ua) p rfl q
    · rw [ite_eq_right ua]
      cases i with
      | zero => exact absurd (Option.some.inj p) ua
      | succ i => exact swap_get (fun i j => same (i+1) (j+1)) p q

theorem gapped_symm {C : Nat} {u v : Int} (near : gapped C u v) : gapped C v u :=
  near.elim (fun e => .inl e.symm) (fun far => .inr (far.imp And.symm And.symm))

theorem alike_symm {r C P : Nat} {n m : Nat → Nat} {ss tt : List (Slot k)}
    (alike : Alike r C P n m ss tt) : Alike r C P m n tt ss :=
  ⟨alike.shape.symm,
    fun g hg i j a b c d p q s t =>
      gapped_symm (alike.near g hg i j c d a b s t p q),
    fun g hg i a c p q => (alike.residue g hg i c a q p).symm⟩

-- Lists of the same shape have the same segments, coordinate by coordinate.
theorem coords_fst : ∀ {ss tt : List (Slot k)}, ss.map shape = tt.map shape →
    (ss.flatMap (·.coords)).map Prod.fst = (tt.flatMap (·.coords)).map Prod.fst
  | [], [], _ => rfl
  | [], _ :: _, e => nomatch e
  | _ :: _, [], e => nomatch e
  | s :: ss, t :: tt, e => by
    rw [List.flatMap_cons, List.flatMap_cons, List.map_append, List.map_append,
      coords_fst (List.cons.inj e).2]
    exact congrArg (· ++ _) (congrArg Prod.snd (List.cons.inj e).1)

theorem chosen_cons (g e y : Nat) (cs : List (Nat × Nat)) :
    ((e, y) :: cs).filterMap (chosen g) =
      if e = g then (y : Int) :: cs.filterMap (chosen g)
      else cs.filterMap (chosen g) := by
  by_cases eg : e = g
  · rw [ite_eq_left eg]; exact List.filterMap_cons_some (ite_eq_left eg)
  · rw [ite_eq_right eg]; exact List.filterMap_cons_none (ite_eq_right eg)

-- Coordinates of segment g at one index sit at one index among its values.
theorem chosen_get {g x x' : Nat} : ∀ {cs cs' : List (Nat × Nat)} {h : Nat},
    cs.map Prod.fst = cs'.map Prod.fst →
    cs[h]? = some (g, x) → cs'[h]? = some (g, x') →
    ∃ i : Nat, (cs.filterMap (chosen g))[i]? = some (x : Int) ∧
      (cs'.filterMap (chosen g))[i]? = some (x' : Int)
  | [], _, _, _, p, _ => nomatch p
  | _ :: _, [], _, _, _, q => nomatch q
  | (e, y) :: cs, (e', y') :: cs', 0, _, p, q => by
    cases p; cases q
    exact ⟨0, by rw [chosen_cons, ite_eq_left rfl]; rfl,
      by rw [chosen_cons, ite_eq_left rfl]; rfl⟩
  | (e, y) :: cs, (e', y') :: cs', h+1, fst, p, q => by
    obtain ⟨i, a, c⟩ := chosen_get (List.cons.inj fst).2 p q
    cases (List.cons.inj fst).1
    by_cases eg : e = g
    · exact ⟨i+1, by rw [chosen_cons, ite_eq_left eg]; exact a,
        by rw [chosen_cons, ite_eq_left eg]; exact c⟩
    · exact ⟨i, by rw [chosen_cons, ite_eq_right eg]; exact a,
        by rw [chosen_cons, ite_eq_right eg]; exact c⟩

theorem coords_move {φ : Nat → Nat → Nat} {cs cs' : List (Nat × Nat)}
    (fst : cs.map Prod.fst = cs'.map Prod.fst)
    (get : ∀ (h g x x' : Nat), cs[h]? = some (g, x) → cs'[h]? = some (g, x') →
      x' = φ g x) : cs' = cs.map (move φ) := by
  apply List.ext_getElem?
  intro h
  have e : (cs[h]?).map Prod.fst = (cs'[h]?).map Prod.fst := by
    rw [← List.getElem?_map, ← List.getElem?_map, fst]
  rw [List.getElem?_map]
  cases p : cs[h]? with
  | none => cases q : cs'[h]? with
    | none => rfl
    | some c' => rw [p, q] at e; nomatch e
  | some c => cases q : cs'[h]? with
    | none => rw [p, q] at e; nomatch e
    | some c' =>
      rw [p, q] at e
      obtain ⟨g, x⟩ := c
      obtain ⟨g', x'⟩ := c'
      cases Option.some.inj e
      exact congrArg some (congrArg (Prod.mk g) (get h g x x' p q))

-- Any renaming that carries the coordinates across is fair on each segment.
theorem alike_fair {r : Nat} {n m : Nat → Nat} {ss tt : List (Slot k)}
    {φ : Nat → Nat → Nat} (alike : Alike r 1 1 n m ss tt)
    (eq : tt.flatMap (·.coords) = (ss.flatMap (·.coords)).map (move φ))
    {g : Nat} (hg : g < r) :
    Fair (n g) (m g) (φ g) (fun x => (g, x) ∈ ss.flatMap (·.coords)) := by
  have spot : ∀ x : Nat, (g, x) ∈ ss.flatMap (·.coords) →
      ∃ i : Nat, (entries n g ss)[i]? = some (x : Int) ∧
        (entries m g tt)[i]? = some (φ g x : Int) := by
    intro x mem
    obtain ⟨h, p⟩ := List.getElem?_of_mem mem
    have q : (tt.flatMap (·.coords))[h]? = some (g, φ g x) := by
      rw [eq, List.getElem?_map, p]; rfl
    obtain ⟨i, a, c⟩ := chosen_get (coords_fst alike.shape) p q
    exact ⟨i+2, a, c⟩
  refine ⟨?_, fun x hx => ?_, fun x z hx hz => ?_⟩
  · have p := alike.near g hg 1 0 _ _ _ _ rfl rfl rfl rfl
    unfold gapped at p; omega
  · obtain ⟨i, a, c⟩ := spot x hx
    have p := alike.near g hg i 0 _ _ _ _ a rfl c rfl
    have q := alike.near g hg i 1 _ _ _ _ a rfl c rfl
    unfold gapped at p q; omega
  · obtain ⟨i, a, c⟩ := spot x hx
    obtain ⟨j, b, d⟩ := spot z hz
    have p := alike.near g hg i j _ _ _ _ a b c d
    unfold gapped at p; omega

theorem remap {r : Nat} {n m : Nat → Nat} {ss tt : List (Slot k)}
    (alike : Alike r 1 1 n m ss tt)
    (low : ∀ c ∈ ss.flatMap (·.coords), c.1 < r) :
    ∃ φ : Nat → Nat → Nat,
      tt.flatMap (·.coords) = (ss.flatMap (·.coords)).map (move φ) ∧
      ∀ g, g < r →
        Fair (n g) (m g) (φ g) (fun x => (g, x) ∈ ss.flatMap (·.coords)) := by
  have fst := coords_fst alike.shape
  have eq : tt.flatMap (·.coords) = (ss.flatMap (·.coords)).map (move
      fun g x => (swap (entries n g ss) (entries m g tt) x).toNat) := by
    refine coords_move fst fun h g x x' p q => ?_
    have hg := low _ (List.mem_of_getElem? p)
    obtain ⟨i, a, c⟩ := chosen_get fst p q
    have same : ∀ (i j : Nat) a c d, (entries n g ss)[i]? = some a →
        (entries n g ss)[j]? = some a → (entries m g tt)[i]? = some c →
        (entries m g tt)[j]? = some d → c = d := by
      intro i j a c d p q s t
      have near := alike.near g hg i j a a c d p q s t
      unfold gapped at near; omega
    have part : swap (entries n g ss) (entries m g tt) x = x' :=
      @swap_get _ _ (i+2) _ _ same a c
    show x' = (swap _ _ (x : Int)).toNat
    rw [part]; exact (Int.toNat_natCast x').symm
  exact ⟨_, eq, fun g hg => alike_fair alike eq hg⟩

end Words.Unfold
