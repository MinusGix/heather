// What a player may open, from what they have solved: pure functions of the
// world index (worlds/index.json's `worlds`), each world's solved level names
// (`solvedOf(id)`, a Set) and the gating rules in force.
//
// - `relaxed`: everything opens. A world whose prerequisites are unfinished
//   is marked and says so (the lemmas it uses are the reference solutions',
//   so nothing is missing from it).
// - `strict`: a world opens once every world it builds on is finished, and
//   a level once every level before it in its world is solved, as in the
//   Natural Number Game's regular rules. What the player has already
//   solved, under relaxed rules perhaps, reopens: a solved level, and a
//   world with a level solved.
//
// The page runs in the player's browser, so this guides; it cannot enforce.

export const GATINGS = ['strict', 'relaxed'];

export function progress(world, solved) {
  return { solved: world.levels.filter((l) => solved.has(l.name)).length, total: world.levels.length };
}

export function worldDone(world, solvedOf) {
  const { solved, total } = progress(world, solvedOf(world.id));
  return solved === total;
}

// The worlds `world` builds on directly that are not finished.
export function unfinished(world, worlds, solvedOf) {
  return world.requires.map((id) => worlds.find((w) => w.id === id)).filter((w) => w && !worldDone(w, solvedOf));
}

// 'done', 'open', or 'waiting' (prerequisites unfinished); whether a waiting
// world opens is the gating's to say (`worldOpens`).
export function worldState(world, worlds, solvedOf) {
  if (worldDone(world, solvedOf)) return 'done';
  return unfinished(world, worlds, solvedOf).length ? 'waiting' : 'open';
}

// A world the player has started reopens whatever the rules, as a level
// they solved does.
export function worldOpens(world, worlds, solvedOf, gating) {
  if (gating !== 'strict' || progress(world, solvedOf(world.id)).solved > 0) return true;
  return unfinished(world, worlds, solvedOf).length === 0;
}

// The first level not solved (0-based), or the first level when all are:
// where a player resumes, and a level that opens under any rules.
export function firstUnsolved(world, solved) {
  const at = world.levels.findIndex((l) => !solved.has(l.name));
  return at < 0 ? 0 : at;
}

// A level the player solved reopens whatever the rules (it may have been
// solved out of order under relaxed rules).
export function levelOpens(world, index, solved, gating) {
  if (gating !== 'strict' || solved.has(world.levels[index]?.name)) return true;
  return world.levels.slice(0, index).every((l) => solved.has(l.name));
}

// The level to show for a request of `index` (0-based): itself when it
// opens, else the first unsolved level, which always does.
export function levelToShow(world, index, solved, gating) {
  return levelOpens(world, index, solved, gating) ? index : firstUnsolved(world, solved);
}

// The arrows the map draws: each world's prerequisites, but not one that
// another of its prerequisites already builds on, however far back (the
// graph's transitive reduction). Programs builds on lists and on the
// natural numbers, and lists on the natural numbers: the map draws
// natural numbers → lists → programs, and the card says both.
export function mapEdges(worlds) {
  const byId = new Map(worlds.map((w) => [w.id, w]));
  const reaches = (from, to, seen = new Set()) => {
    if (from === to) return true;
    if (seen.has(from)) return false;
    seen.add(from);
    return (byId.get(from)?.requires ?? []).some((r) => reaches(r, to, seen));
  };
  return worlds.flatMap((w) =>
    w.requires
      .filter((r) => byId.has(r) && !w.requires.some((other) => other !== r && reaches(other, r)))
      .map((r) => [r, w.id]),
  );
}
