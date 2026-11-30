// Render each page of a PDF to PNG using macOS PDFKit (no third-party software).
// Usage: swift scripts/pdf_to_png.swift input.pdf outdir [scale]
import AppKit
import PDFKit
let args = CommandLine.arguments
guard args.count >= 3, let doc = PDFDocument(url: URL(fileURLWithPath: args[1])) else {
    print("usage: pdf_to_png input.pdf outdir [scale]"); exit(2)
}
let scale = args.count >= 4 ? CGFloat(Double(args[3]) ?? 2.0) : 2.0
for i in 0..<doc.pageCount {
    guard let page = doc.page(at: i) else { continue }
    let box = page.bounds(for: .mediaBox)
    let size = NSSize(width: box.width * scale, height: box.height * scale)
    let img = NSImage(size: size)
    img.lockFocus()
    NSColor.white.set(); NSRect(origin: .zero, size: size).fill()
    let ctx = NSGraphicsContext.current!.cgContext
    ctx.scaleBy(x: scale, y: scale)
    page.draw(with: .mediaBox, to: ctx)
    img.unlockFocus()
    let rep = NSBitmapImageRep(data: img.tiffRepresentation!)!
    let png = rep.representation(using: .png, properties: [:])!
    try! png.write(to: URL(fileURLWithPath: "\(args[2])/page-\(String(format: "%02d", i+1)).png"))
}
print("pages: \(doc.pageCount)")
