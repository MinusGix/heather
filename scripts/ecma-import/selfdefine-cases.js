// Only ordinary data properties. "value" on each descriptor object
// points at the node to be installed on the next pass.
function selfdefineCase([edges, start, steps]) {
  const target = Object.create(null);
  const key = Symbol("cursor");
  const nodes = edges.map(() => Object.create(null));
  edges.forEach((next, i) => { nodes[i].value = nodes[next]; });
  target[key] = nodes[start];
  for (let j = 0; j < steps; ++j) {
    if (Object.defineProperties(target, target) !== target) {
      throw new Error("unexpected result of Object.defineProperties");
    }
  }
  function onlyData(object, name) {
    const keys = Reflect.ownKeys(object);
    const d = Reflect.getOwnPropertyDescriptor(object, name);
    if (Object.getPrototypeOf(object) !== null || !Object.isExtensible(object)
        || keys.length !== 1 || keys[0] !== name || !d || !("value" in d)) {
      throw new Error("unexpected graph shape");
    }
    return d;
  }
  nodes.forEach((object, i) => {
    const link = onlyData(object, "value");
    if (link.value !== nodes[edges[i]] || !link.writable || !link.enumerable || !link.configurable) {
      throw new Error("source node changed");
    }
  });
  const p = onlyData(target, key);
  return [nodes.indexOf(p.value), p.writable, p.enumerable, p.configurable];
}
