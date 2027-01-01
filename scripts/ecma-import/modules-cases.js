// The shell supplies two module URLs. In a browser build the same
// graph in topological order, using a fresh blob for each module.
async function modulesCase([name, graph]) {
  const urls = new Map();
  try {
    if (Array.isArray(graph)) {
      for (const [label, body] of graph) {
        const source = body.replace(/"\.\/([abpq])\.mjs"/g, (_, key) => {
          if (!urls.has(key)) throw new Error("missing module " + key);
          return JSON.stringify(urls.get(key));
        });
        urls.set(label, URL.createObjectURL(new Blob([source], { type: "text/javascript" })));
      }
    }
    const root = await import(urls.get("root") || graph.root);
    if (!Object.prototype.hasOwnProperty.call(root, name)) return "absent";
    const value = root[name];
    if (value === 42) return "number";
    if (value === await import(urls.get("p") || graph.p)) return "namespace";
    throw new Error("unexpected value for " + name);
  } finally {
    for (const url of urls.values()) URL.revokeObjectURL(url);
  }
}
