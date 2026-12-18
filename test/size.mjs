import { gzipSync } from "node:zlib";
import { build } from "esbuild";

for (const [entry, budget] of [["decode", 15], ["index", 20]]) {
  const result = await build({
    entryPoints: ["src/" + entry + ".ts"], format: "esm", platform: "browser",
    target: "es2022", bundle: true, minify: true, write: false, metafile: true,
  });
  if (Object.keys(result.metafile.inputs).some(file => file.includes("node_modules/"))) {
    throw new Error("Unexpected runtime dependency");
  }
  const bytes = result.outputFiles[0].contents;
  const gzip = gzipSync(bytes).length;
  console.log(entry, bytes.length, "bytes minified,", gzip, "bytes gzipped");
  if (gzip > budget * 1024) throw new Error("Bundle exceeds " + budget + " KiB");
}
