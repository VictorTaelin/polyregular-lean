-- Slots of a template member, with the copy numbers taken out
-- ===========================================================
-- A coordinate of a slot on the member at n is (kind, offset). Its digit
-- forgets the copy number: it is the place of (kind at copy 0, offset) in
-- the menu, the list of the sites of the member at n = 1. Its value is the
-- loop and the copy number, when the kind is a further copy. The code of a
-- slot is the old tag and the packed digits, as its tag, and the values, as
-- its coordinates. Slots with coordinates at real sites have different
-- codes. Moving the copy numbers of a slot moves the values of its code.
import Tour

namespace Words.Unfold

variable {A : Type} {d k : Nat}

def grid (P : List (Kind × List A)) : List (Kind × Nat) :=
  P.flatMap (fun p => (List.range p.2.length).map (fun o => (p.1, o)))

def menu (τ : Template A) : List (Kind × Nat) := grid (plan τ (fun _ => 1))

def place (P : List (Kind × List A)) (c : Kind × Nat) : Nat × Nat :=
  ((P.map Prod.fst).idxOf c.1, c.2)

def pack (base : Nat) : List Nat → Nat
  | [] => 0
  | a::as => pack base as * base + (a+1)

def digit (M : List (Kind × Nat)) (c : Kind × Nat) : Nat :=
  M.idxOf (lift (fun _ _ => 0) c)

def value : Kind × Nat → Option (Nat × Nat)
  | (.rep g x, _) => some (g, x)
  | (.lit _, _) => none

def encode (t : Nat) (M : List (Kind × Nat)) (P : List (Kind × List A))
    (le : d ≤ k) (s : Slot d) : Slot k where
  tag := pack (M.length+1) ((s.coords.map (kind P)).map (digit M)) * t + s.tag
  coords := (s.coords.map (kind P)).filterMap value
  arity := Nat.le_trans (List.length_filterMap_le _ _)
    (by rw [List.length_map]; exact Nat.le_trans s.arity le)

def shift (φ : Nat → Nat → Nat) (P Q : List (Kind × List A))
    (cs : List (Nat × Nat)) : List (Nat × Nat) :=
  ((cs.map (kind P)).map (lift φ)).map (place Q)

def carry (φ : Nat → Nat → Nat) (P Q : List (Kind × List A)) (s : Slot d) :
    Slot d where
  tag := s.tag
  coords := shift φ P Q s.coords
  arity := by
    rw [shift, List.length_map, List.length_map, List.length_map]
    exact s.arity

theorem mem_grid {P : List (Kind × List A)} {c : Kind × Nat} :
    c ∈ grid P ↔ ∃ u, (c.1, u) ∈ P ∧ c.2 < u.length := by
  unfold grid
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨⟨κ,u⟩, hp, hc⟩
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hc
    exact ⟨u, hp, List.mem_range.mp ho⟩
  · rintro ⟨u, hp, lt⟩
    exact ⟨(c.1, u), hp, List.mem_map.mpr ⟨c.2, List.mem_range.mpr lt, rfl⟩⟩

theorem grid_length (P : List (Kind × List A)) :
    (grid P).length = (P.map Prod.snd).flatten.length := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    rw [grid, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range, List.map_cons, List.flatten_cons, List.length_append,
      ← ih]
    rfl

theorem menu_length (τ : Template A) : (menu τ).length ≤ 2 * τ.size := by
  rw [menu, grid_length, plan_flatten, Nat.mul_comm]
  exact τ.word_length (fun _ => 1) 1 (fun _ => Nat.le_refl 1)

theorem menu_mem {τ : Template A} {n : Nat → Nat} {c : Kind × Nat}
    (mem : c ∈ grid (plan τ n)) : lift (fun _ _ => 0) c ∈ menu τ := by
  obtain ⟨u, hp, lt⟩ := mem_grid.mp mem
  exact mem_grid.mpr ⟨u, plan_move _ hp (fun _ _ _ => Nat.one_pos), lt⟩

theorem kind_grid {P : List (Kind × List A)} {c : Nat × Nat} {u : List A}
    (here : (P.map Prod.snd)[c.1]? = some u) (lt : c.2 < u.length) :
    c.1 < P.length ∧ kind P c ∈ grid P := by
  rw [List.getElem?_map] at here
  cases h : P[c.1]? with
  | none => rw [h] at here; nomatch here
  | some p =>
    rw [h] at here
    refine ⟨(List.getElem?_eq_some_iff.mp h).1, mem_grid.mpr ⟨u, ?_, lt⟩⟩
    show ((P[c.1]?.getD (.lit 0, [])).1, u) ∈ P
    rw [h, ← Option.some.inj here]
    exact List.mem_of_getElem? h

theorem kind_inj {P : List (Kind × List A)} (nodup : (P.map Prod.fst).Nodup)
    {c e : Nat × Nat} (hc : c.1 < P.length) (he : e.1 < P.length)
    (eq : kind P c = kind P e) : c = e := by
  have fst (a : Nat × Nat) (h : a.1 < P.length) : (kind P a).1 =
      (P.map Prod.fst)[a.1]'(by rw [List.length_map]; exact h) := by
    rw [kind, List.getElem?_eq_getElem h, List.getElem_map]; rfl
  have same := (fst c hc).symm.trans ((congrArg Prod.fst eq).trans (fst e he))
  have snd : (kind P c).2 = (kind P e).2 := congrArg Prod.snd eq
  exact Prod.ext (nodup.getElem_inj.mp same) snd

theorem kind_place {P : List (Kind × List A)} {c : Kind × Nat}
    (mem : c.1 ∈ P.map Prod.fst) :
    (place P c).1 < P.length ∧ kind P (place P c) = c := by
  have lt := List.idxOf_lt_length_of_mem mem
  have here := List.getElem_idxOf lt
  rw [List.getElem_map] at here
  rw [List.length_map] at lt
  refine ⟨lt, Prod.ext ?_ rfl⟩
  show (P[(P.map Prod.fst).idxOf c.1]?.getD (.lit 0, [])).1 = c.1
  rw [List.getElem?_eq_getElem lt]
  exact here

theorem shift_kind {φ : Nat → Nat → Nat} {P Q : List (Kind × List A)}
    {cs : List (Nat × Nat)}
    (fit : ∀ c ∈ cs, (lift φ (kind P c)).1 ∈ Q.map Prod.fst) :
    (∀ c ∈ shift φ P Q cs, c.1 < Q.length) ∧
      (shift φ P Q cs).map (kind Q) = (cs.map (kind P)).map (lift φ) := by
  constructor
  · intro c mem
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp mem
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    exact (kind_place (fit c hc)).1
  · rw [shift, List.map_map]
    refine (List.map_congr_left fun b hb => ?_).trans (List.map_id _)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    exact (kind_place (fit c hc)).2

theorem mixed {t a b x y : Nat} (hx : x < t) (hy : y < t)
    (eq : a * t + x = b * t + y) : a = b ∧ x = y := by
  rcases Nat.lt_trichotomy a b with l | e | g
  · have := Nat.mul_le_mul_right t l
    rw [Nat.succ_mul] at this; omega
  · subst e; omega
  · have := Nat.mul_le_mul_right t g
    rw [Nat.succ_mul] at this; omega

theorem pack_lt (base : Nat) (as : List Nat) (small : ∀ a ∈ as, a + 1 < base) :
    pack base as < base ^ as.length := by
  induction as with
  | nil => exact Nat.one_pos
  | cons a as ih =>
    have la := small a List.mem_cons_self
    have m := Nat.mul_le_mul_right base
      (ih (fun b mem => small b (List.mem_cons_of_mem a mem)))
    rw [Nat.succ_mul] at m
    rw [pack, List.length_cons, Nat.pow_succ]
    omega

theorem pack_inj (base : Nat) : ∀ (as bs : List Nat),
    (∀ a ∈ as, a + 1 < base) → (∀ b ∈ bs, b + 1 < base) →
    pack base as = pack base bs → as = bs
  | [], [], _, _, _ => rfl
  | [], b::bs, _, _, eq => by rw [pack, pack] at eq; omega
  | a::as, [], _, _, eq => by rw [pack, pack] at eq; omega
  | a::as, b::bs, ha, hb, eq => by
    rw [pack, pack] at eq
    obtain ⟨rest, head⟩ := mixed (ha a List.mem_cons_self)
      (hb b List.mem_cons_self) eq
    rw [pack_inj base as bs (fun x mem => ha x (List.mem_cons_of_mem a mem))
      (fun x mem => hb x (List.mem_cons_of_mem b mem)) rest,
      show a = b by omega]

theorem idx_inj {M : List (Kind × Nat)} {a b : Kind × Nat} (mem : a ∈ M)
    (eq : M.idxOf a = M.idxOf b) : a = b := by
  have ha := List.idxOf_lt_length_of_mem mem
  have hb : M.idxOf b < M.length := eq ▸ ha
  have pa : M[M.idxOf a]? = some a :=
    (List.getElem?_eq_getElem ha).trans (congrArg some (List.getElem_idxOf ha))
  have pb : M[M.idxOf b]? = some b :=
    (List.getElem?_eq_getElem hb).trans (congrArg some (List.getElem_idxOf hb))
  rw [eq, pb] at pa
  exact (Option.some.inj pa).symm

theorem map_inj {α β : Type} {f : α → β} : ∀ {as bs : List α},
    (∀ a ∈ as, ∀ b ∈ bs, f a = f b → a = b) → as.map f = bs.map f → as = bs
  | [], [], _, _ => rfl
  | [], _::_, _, e => nomatch e
  | _::_, [], _, e => nomatch e
  | a::as, b::bs, inj, e => by
    rw [inj a List.mem_cons_self b List.mem_cons_self (List.cons.inj e).1,
      map_inj (fun x hx y hy => inj x (List.mem_cons_of_mem _ hx) y
        (List.mem_cons_of_mem _ hy)) (List.cons.inj e).2]

theorem kinds_inj {M : List (Kind × Nat)} : ∀ {ks ls : List (Kind × Nat)},
    (∀ c ∈ ks, lift (fun _ _ => 0) c ∈ M) →
    ks.map (digit M) = ls.map (digit M) →
    ks.filterMap value = ls.filterMap value → ks = ls
  | [], [], _, _, _ => rfl
  | [], _::_, _, ds, _ => nomatch ds
  | _::_, [], _, ds, _ => nomatch ds
  | (κ,o)::ks, (ν,p)::ls, sub, ds, vs => by
    have zero := idx_inj (sub _ List.mem_cons_self) (List.cons.inj ds).1
    have snd : o = p := congrArg Prod.snd zero
    have fst : κ.move (fun _ _ => 0) = ν.move (fun _ _ => 0) :=
      congrArg Prod.fst zero
    have rest := kinds_inj (fun c mem => sub c (List.mem_cons_of_mem _ mem))
      (List.cons.inj ds).2
    subst snd
    cases κ with
    | lit b =>
      cases ν with
      | lit c => cases fst; rw [rest vs]
      | rep g x => cases fst
    | rep g x =>
      cases ν with
      | lit c => cases fst
      | rep h z =>
        cases fst
        have both : (g, x) :: ks.filterMap value = (g, z) :: ls.filterMap value := vs
        rw [rest (List.cons.inj both).2,
          show x = z from congrArg Prod.snd (List.cons.inj both).1]

theorem slot_ext {a b : Slot k} (tag : a.tag = b.tag)
    (coords : a.coords = b.coords) : a = b := by
  obtain ⟨_, _, _⟩ := a
  obtain ⟨_, _, _⟩ := b
  cases tag
  cases coords
  rfl

theorem digit_lt {M : List (Kind × Nat)} {P : List (Kind × List A)}
    (sub : ∀ c ∈ grid P, lift (fun _ _ => 0) c ∈ M) {cs : List (Nat × Nat)}
    (real : ∀ c ∈ cs, c.1 < P.length ∧ kind P c ∈ grid P) :
    ∀ a ∈ (cs.map (kind P)).map (digit M), a + 1 < M.length + 1 := by
  intro a mem
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp mem
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
  exact Nat.succ_lt_succ (List.idxOf_lt_length_of_mem (sub _ (real c hc).2))

theorem kind_mem {P : List (Kind × List A)} {cs : List (Nat × Nat)}
    (real : ∀ c ∈ cs, c.1 < P.length ∧ kind P c ∈ grid P) {κ : Kind}
    (mem : κ ∈ (cs.map (kind P)).map Prod.fst) : ∃ u, (κ, u) ∈ P := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp mem
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
  obtain ⟨u, hu, _⟩ := mem_grid.mp (real c hc).2
  exact ⟨u, hu⟩

theorem shift_length (φ : Nat → Nat → Nat) (P Q : List (Kind × List A))
    (cs : List (Nat × Nat)) : (shift φ P Q cs).length = cs.length := by
  rw [shift, List.length_map, List.length_map, List.length_map]

theorem shift_append (φ : Nat → Nat → Nat) (P Q : List (Kind × List A))
    (as bs : List (Nat × Nat)) :
    shift φ P Q (as ++ bs) = shift φ P Q as ++ shift φ P Q bs := by
  simp only [shift, List.map_append]

theorem encode_inj {t : Nat} {M : List (Kind × Nat)} {P : List (Kind × List A)}
    (le : d ≤ k) (nodup : (P.map Prod.fst).Nodup)
    (sub : ∀ c ∈ grid P, lift (fun _ _ => 0) c ∈ M) {s r : Slot d}
    (hs : ∀ c ∈ s.coords, c.1 < P.length ∧ kind P c ∈ grid P)
    (hr : ∀ c ∈ r.coords, c.1 < P.length ∧ kind P c ∈ grid P)
    (ts : s.tag < t) (tr : r.tag < t)
    (eq : encode t M P le s = encode t M P le r) : s = r := by
  obtain ⟨packs, tag⟩ := mixed ts tr (congrArg Slot.tag eq)
  have kinds : s.coords.map (kind P) = r.coords.map (kind P) := kinds_inj
    (fun c mem => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp mem
      exact sub _ (hs a ha).2)
    (pack_inj _ _ _ (digit_lt sub hs) (digit_lt sub hr) packs) (congrArg Slot.coords eq)
  have coords := map_inj
    (fun a ha b hb e => kind_inj nodup (hs a ha).1 (hr b hb).1 e) kinds
  exact slot_ext tag coords

theorem encode_tag {t : Nat} {M : List (Kind × Nat)} {P : List (Kind × List A)}
    (le : d ≤ k) (sub : ∀ c ∈ grid P, lift (fun _ _ => 0) c ∈ M) {s : Slot d}
    (real : ∀ c ∈ s.coords, c.1 < P.length ∧ kind P c ∈ grid P)
    (ts : s.tag < t) : (encode t M P le s).tag < t * (M.length+1)^d := by
  have lt := pack_lt (M.length+1) _ (digit_lt sub real)
  rw [List.length_map, List.length_map] at lt
  have up : (M.length+1)^s.coords.length ≤ (M.length+1)^d :=
    Nat.pow_le_pow_right (Nat.succ_pos _) s.arity
  have m := Nat.mul_le_mul_right t (Nat.lt_of_lt_of_le lt up)
  rw [Nat.succ_mul] at m
  show pack _ _ * t + s.tag < _
  rw [Nat.mul_comm t]
  omega

theorem mem_value {ks : List (Kind × Nat)} {g x : Nat} :
    (g, x) ∈ ks.filterMap value ↔ Kind.rep g x ∈ ks.map Prod.fst := by
  rw [List.mem_filterMap, List.mem_map]
  constructor
  · rintro ⟨⟨κ,o⟩, mem, eq⟩
    cases κ with
    | lit b => nomatch eq
    | rep e z => cases eq; exact ⟨_, mem, rfl⟩
  · rintro ⟨⟨κ,o⟩, mem, eq⟩
    cases eq
    exact ⟨_, mem, rfl⟩

theorem encode_carry {t : Nat} {M : List (Kind × Nat)}
    {P Q : List (Kind × List A)} (le : d ≤ k) (φ : Nat → Nat → Nat) (s : Slot d)
    (fit : ∀ c ∈ s.coords, (lift φ (kind P c)).1 ∈ Q.map Prod.fst) :
    (encode t M Q le (carry φ P Q s)).tag = (encode t M P le s).tag ∧
      (encode t M Q le (carry φ P Q s)).coords =
        (encode t M P le s).coords.map (move φ) := by
  have digits : ((s.coords.map (kind P)).map (lift φ)).map (digit M) =
      (s.coords.map (kind P)).map (digit M) := by
    rw [List.map_map]
    exact List.map_congr_left fun c _ => by obtain ⟨κ,o⟩ := c; cases κ <;> rfl
  have values : ((s.coords.map (kind P)).map (lift φ)).filterMap value =
      ((s.coords.map (kind P)).filterMap value).map (move φ) := by
    rw [List.filterMap_map, List.map_filterMap]
    exact congrArg (fun f => List.filterMap f _)
      (funext fun c => by obtain ⟨κ,o⟩ := c; cases κ <;> rfl)
  constructor
  · show pack _ (((shift φ P Q s.coords).map (kind Q)).map (digit M)) * t + _ = _
    rw [(shift_kind fit).2, digits]
    rfl
  · show ((shift φ P Q s.coords).map (kind Q)).filterMap value = _
    rw [(shift_kind fit).2, values]
    rfl

end Words.Unfold
