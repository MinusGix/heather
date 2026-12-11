// The gating rules (web/src/progress.js), without a browser or the module.
//
//   node web/test/progress.mjs

import assert from 'node:assert/strict';
import { test } from 'node:test';

import { firstUnsolved, levelOpens, levelToShow, mapEdges, worldOpens, worldState } from '../src/progress.js';

const level = (name) => ({ name });
const worlds = [
  { id: 'nat', requires: [], levels: ['a', 'b', 'c'].map(level) },
  { id: 'logic', requires: [], levels: ['p'].map(level) },
  { id: 'mul', requires: ['nat'], levels: ['m1', 'm2'].map(level) },
  { id: 'both', requires: ['nat', 'logic'], levels: ['x'].map(level) },
];
const byId = (id) => worlds.find((w) => w.id === id);
const solving = (solved) => (id) => new Set(solved[id] ?? []);

test('a world opens under strict rules once what it builds on is finished', () => {
  let solvedOf = solving({ nat: ['a', 'b'] });
  assert.equal(worldState(byId('mul'), worlds, solvedOf), 'waiting');
  assert.equal(worldOpens(byId('mul'), worlds, solvedOf, 'strict'), false);
  assert.equal(worldOpens(byId('mul'), worlds, solvedOf, 'relaxed'), true);
  assert.equal(worldOpens(byId('nat'), worlds, solvedOf, 'strict'), true, 'no prerequisites');

  solvedOf = solving({ nat: ['a', 'b', 'c'] });
  assert.equal(worldState(byId('nat'), worlds, solvedOf), 'done');
  assert.equal(worldOpens(byId('mul'), worlds, solvedOf, 'strict'), true);
  // Every prerequisite, not some.
  assert.equal(worldOpens(byId('both'), worlds, solvedOf, 'strict'), false);
  solvedOf = solving({ nat: ['a', 'b', 'c'], logic: ['p'] });
  assert.equal(worldOpens(byId('both'), worlds, solvedOf, 'strict'), true);
  // A world started under relaxed rules reopens.
  solvedOf = solving({ mul: ['m2'] });
  assert.equal(worldOpens(byId('mul'), worlds, solvedOf, 'strict'), true);
});

test('a level opens under strict rules once every level before it is solved', () => {
  const nat = byId('nat');
  const solved = new Set(['a']);
  assert.equal(levelOpens(nat, 0, solved, 'strict'), true);
  assert.equal(levelOpens(nat, 1, solved, 'strict'), true);
  assert.equal(levelOpens(nat, 2, solved, 'strict'), false, '`b` is not solved');
  assert.equal(levelOpens(nat, 2, solved, 'relaxed'), true);
  assert.equal(firstUnsolved(nat, solved), 1);
  assert.equal(levelToShow(nat, 2, solved, 'strict'), 1);
  assert.equal(levelToShow(nat, 2, solved, 'relaxed'), 2);
  // A level solved out of order (under relaxed rules) reopens.
  assert.equal(levelOpens(nat, 2, new Set(['c']), 'strict'), true);
  assert.equal(levelOpens(nat, 1, new Set(['c']), 'strict'), false);
  // All solved: everything opens, and a player resumes at the start.
  assert.equal(firstUnsolved(nat, new Set(['a', 'b', 'c'])), 0);
});

test('the map draws an arrow only where no other prerequisite already leads', () => {
  const graph = [
    { id: 'nat', requires: [] },
    { id: 'lists', requires: ['nat'] },
    { id: 'programs', requires: ['nat', 'lists'] },
    { id: 'logic', requires: [] },
    { id: 'both', requires: ['logic', 'programs', 'nat'] },
  ];
  assert.deepEqual(mapEdges(graph), [
    ['nat', 'lists'],
    ['lists', 'programs'],
    ['logic', 'both'],
    ['programs', 'both'],
  ]);
});
