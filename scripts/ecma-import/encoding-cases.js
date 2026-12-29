function encodingCase({units, space}) {
  const source = String.fromCharCode(...units);
  const encoder = new TextEncoder();
  const memory = new Uint8Array(space + 2).fill(0xa5);
  const destination = memory.subarray(1, 1 + space);
  const {read, written} = encoder.encodeInto(source, destination);
  if (memory[0] !== 0xa5 || memory[space + 1] !== 0xa5) {
    throw new Error("TextEncoder wrote outside its view");
  }
  return [Array.from(encoder.encode(source)), read, written, Array.from(destination)];
}
